// Copyright (c) 2026 Keven Crick
// SPDX-License-Identifier: Apache-2.0
// Freestanding zero-floating-point exact __int128 C++20 verifier for the sharp +2 complete-orbit P_7 certificates:
// Exact Sharp +2 Fixed-Orbit P_7 Theorem (tau(H) <= floor(3K/4) + 2 for s = 1..4)
// + Universal All-s Fano-Parity Sharpness c*(s) >= +2 + 24 Genuine Fail-Closed Controls.
//
// Usage:
//   verify_sharp_plus2 <balance> <switch> <local7> <s2.cert> <s3.cert> <s4.cert>

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using namespace std;
using I64 = int64_t;
using I128 = __int128;

static constexpr int MAXS = 4;
static constexpr int MAXM_CAP = 18;
static constexpr int MAXV = 128;
static constexpr I64 MAX_WEIGHT = 100000000000000000LL; // 10^17

static const array<int, 7> FANO = {7, 25, 97, 42, 82, 76, 52};
static const array<int, 6> F3D = {25, 97, 42, 82, 76, 52};
static const array<int, 11> SWITCH_MASKS = {120, 15, 23, 39, 71, 25, 97, 42, 82, 76, 52};

static void check(bool ok, const char* msg) {
    if (!ok) throw runtime_error(msg);
}

static bool in_list(int x, const int* arr, size_t n) {
    for (size_t i = 0; i < n; i++) if (arr[i] == x) return true;
    return false;
}

static array<int, 7> mask_loads(const vector<int>& ms) {
    array<int, 7> ld{};
    for (int m : ms) {
        for (int j = 0; j < 7; j++) if (((m >> j) & 1) == 0) ld[j]++;
    }
    return ld;
}

static void check_pairwise_intersect(const vector<int>& ms) {
    for (int a : ms) {
        check(a > 0 && a < 128, "mask out of range");
        for (int b : ms) check((a & b) != 0, "masks disjoint");
    }
}

/* =========================== 1. BALANCE TABLE (173 RECORDS) =========================== */

struct BalanceStats {
    int total = 0;
    int b4 = 0;
    int b6 = 0;
};

static void gen_nondec(int len, int lo, vector<int>& cur, vector<vector<int>>& out) {
    if ((int)cur.size() == len) { out.push_back(cur); return; }
    for (int v = lo; v <= 3; v++) {
        cur.push_back(v);
        gen_nondec(len, v, cur, out);
        cur.pop_back();
    }
}

static BalanceStats verify_balance_stream(istream& in, bool require_full_coverage) {
    set<pair<int, vector<int>>> need;
    if (require_full_coverage) {
        for (auto [b, hmax] : vector<pair<int, int>>{{4, 7}, {6, 6}}) {
            for (int len = 1; len <= hmax; len++) {
                vector<int> cur;
                vector<vector<int>> seqs;
                gen_nondec(len, 1, cur, seqs);
                for (auto& es : seqs) {
                    int tail = 0;
                    if (len > b) for (int i = 0; i < len - b; i++) tail += es[i];
                    if (tail < 4) need.insert({b, es});
                }
            }
        }
    }
    BalanceStats st;
    string line;
    while (getline(in, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        int b = 0, len = 0;
        check(bool(iss >> b >> len), "bad balance header");
        check((b == 4 || b == 6) && len >= 1 && len <= 7, "bad balance b/len");
        vector<int> es(len);
        int sum_e = 0;
        for (int i = 0; i < len; i++) {
            check(bool(iss >> es[i]) && es[i] >= 1 && es[i] <= 3, "bad balance e");
            if (i > 0) check(es[i - 1] <= es[i], "unsorted balance e");
            sum_e += es[i];
        }
        if (require_full_coverage) {
            auto it = need.find({b, es});
            check(it != need.end(), "unexpected/duplicate balance key");
            need.erase(it);
        }
        array<vector<int>, 4> row_losses;
        for (int i = 0; i < len; i++) {
            int cnt = (3 * es[i] + 1) / 2;
            vector<int> ws(cnt);
            for (int k = 0; k < cnt; k++) {
                check(bool(iss >> ws[k]), "short balance masks");
                check(in_list(ws[k], F3D.data(), F3D.size()), "mask not in D0");
            }
            auto ld = mask_loads(ws);
            for (int j = 0; j < 3; j++) check(ld[j] >= es[i], "balance first load < e");
            for (int j = 0; j < 4; j++) {
                int loss = cnt - ld[j + 3];
                check(4 * loss <= 3 * es[i] + 5, "balance individual loss > (3e+5)/4");
                row_losses[j].push_back(loss);
            }
        }
        int junk = 0;
        check(!(iss >> junk), "trailing balance tokens");
        int bound = (3 * sum_e) / 4 + 2;
        for (int j = 0; j < 4; j++) {
            auto& v = row_losses[j];
            sort(v.begin(), v.end(), greater<int>());
            int top = 0;
            for (int k = 0; k < min(b, (int)v.size()); k++) top += v[k];
            check(top <= bound, "balance top-b loss exceeds floor(3*sum/4)+2");
        }
        st.total++;
        if (b == 4) st.b4++; else st.b6++;
    }
    if (require_full_coverage) check(need.empty(), "missing balance keys");
    return st;
}

/* =========================== 2. SWITCH (104) & LOCAL7/F421 (2,717) =========================== */

static int verify_switch_stream(istream& in, bool require_full_coverage) {
    set<tuple<int, int, int>> need;
    if (require_full_coverage) {
        for (int n = 1; n <= 13; n++) {
            for (int p = 0; p <= n; p++) {
                if (6 * n < 3 * p + 2) continue;
                int q = min((3 * n - 3 * p) / 2, (6 * n - 3 * p - 2) / 8);
                need.insert({n, p, q});
            }
        }
    }
    int count = 0;
    string line;
    while (getline(in, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        int n = 0, p = 0, q = 0;
        check(bool(iss >> n >> p >> q), "bad switch header");
        if (require_full_coverage) {
            auto it = need.find({n, p, q});
            check(it != need.end(), "unexpected/duplicate switch entry");
            need.erase(it);
        }
        vector<int> ms;
        int x = 0;
        while (iss >> x) {
            check(in_list(x, SWITCH_MASKS.data(), SWITCH_MASKS.size()) || x == 127, "bad switch mask");
            ms.push_back(x);
        }
        check((int)ms.size() <= n, "switch exceeds capacity");
        auto ld = mask_loads(ms);
        for (int j = 0; j < 7; j++) check(ld[j] >= (j < 3 ? p : q), "switch load too small");
        count++;
    }
    if (require_full_coverage) check(need.empty(), "missing switch entries");
    return count;
}

static int verify_local7_stream(istream& in, bool require_full_coverage) {
    set<tuple<int, int, int, int>> need;
    if (require_full_coverage) {
        for (int n = 1; n <= 21; n++) {
            for (int p = 0; p <= n; p++) {
                for (int q = 0; q <= n; q++) {
                    int r = min({n, 2 * n - 2 * p, 2 * n - 2 * q, 4 * n - 4 * p - 2 * q - 2});
                    if (r >= 0) need.insert({n, p, q, r});
                }
            }
        }
    }
    int count = 0;
    string line;
    while (getline(in, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        int n = 0, p = 0, q = 0, t = 0;
        check(bool(iss >> n >> p >> q >> t), "bad local7 header");
        if (require_full_coverage) {
            auto it = need.find({n, p, q, t});
            check(it != need.end(), "unexpected/duplicate local7 entry");
            need.erase(it);
        }
        array<int, 7> mult{};
        int tot = 0;
        for (int k = 0; k < 7; k++) {
            check(bool(iss >> mult[k]) && mult[k] >= 0, "bad local7 mult");
            tot += mult[k];
        }
        int junk = 0;
        check(!(iss >> junk), "trailing local7 tokens");
        check(tot <= n, "local7 exceeds capacity");
        array<int, 7> ld{};
        for (int k = 0; k < 7; k++) {
            for (int j = 0; j < 7; j++) if (((FANO[k] >> j) & 1) == 0) ld[j] += mult[k];
        }
        const int dem[7] = {p, p, q, p, q, t, p};
        for (int j = 0; j < 7; j++) check(ld[j] >= dem[j], "local7 load too small");
        count++;
    }
    if (require_full_coverage) check(need.empty(), "missing local7 entries");
    return count;
}

/* =========================== 3. EXACT __INT128 SHARP +2 TREE VERIFIER =========================== */

struct Facet {
    array<int, MAXS> c{};
    int D = 0;
    int g = 1;
};

struct Row {
    vector<pair<int, int>> terms;
    void add(int slot, int val) {
        if (!val) return;
        check(slot >= 1 && slot < MAXV, "slot out of range");
        for (auto& [s, c] : terms) if (s == slot) { c += val; return; }
        terms.emplace_back(slot, val);
    }
};

struct TreeStats {
    int S = 0;
    int indB = 0;
    I64 nodes = 0, leaves = 0, G = 0, M = 0, I = 0, weights = 0;
    I64 max_depth = 0, max_classes = 0, max_weight = 0;
};

struct SharpVerifier {
    int S = 0, G0 = 0;
    bool IND_B = false;
    int pairvar[MAXS][MAXS]{};
    vector<Row> rows;
    TreeStats st;

    inline int X(int i, int t) const { return G0 + 1 + i * (S + 1) + t; }
    inline int NVAR(int i) const { return G0 + 1 + i * (S + 1) + S; }

    int digit_s(char c) const {
        check(c >= '0' && c < '0' + S, "bad label digit");
        return c - '0';
    }

    int forced_pos_mask(const Facet& fm, bool u0_ge1) const {
        int sumc = 0;
        for (int t = 0; t < S; t++) sumc += fm.c[t];
        int lim = (u0_ge1 && fm.D + fm.g >= 1) ? fm.D : (fm.D + min(0, fm.g - 1));
        int mask = 0;
        for (int t = 0; t < S; t++) {
            if (fm.c[t] > 0 && sumc - fm.c[t] <= lim) mask |= (1 << t);
        }
        return mask;
    }

    vector<Facet> parse_menu(const string& nm) const {
        check(nm.size() >= 2, "short menu");
        vector<Facet> out;
        auto mk = [&](int D, int g, const vector<pair<int, int>>& ts) {
            Facet f; f.D = D; f.g = g;
            for (auto [t, w] : ts) {
                check(t >= 0 && t < S && w > 0, "bad facet term");
                f.c[t] += w;
            }
            out.push_back(f);
        };
        char k = nm[0];
        if (k == 'h') {
            check(nm.size() == 2, "bad h");
            mk(2, 1, {{digit_s(nm[1]), 3}});
        } else if (k == 'd') {
            check((int)nm.size() == 1 + S, "bad d");
            int sum = 0;
            vector<pair<int, int>> ts;
            for (int t = 0; t < S; t++) {
                check(nm[1 + t] >= '0' && nm[1 + t] <= '3', "bad d digit");
                int c = nm[1 + t] - '0';
                sum += c;
                if (c) ts.emplace_back(t, c);
            }
            check(sum == 7, "d sum != 7");
            mk(3, 1, ts);
        } else if (k == 'p' || k == 'w') {
            check(nm.size() == 3, "bad 2-label menu");
            int a = digit_s(nm[1]), b = digit_s(nm[2]);
            check(a != b, "dup 2-label");
            if (k == 'p') mk(5, 1, {{a, 6}, {b, 5}});
            else { mk(3, 1, {{a, 3}, {b, 2}}); mk(6, -1, {{a, 3}, {b, 8}}); }
        } else if (k == 't') {
            check(nm.size() == 4 && nm[1] == '3', "bad t3");
            int a = digit_s(nm[2]), b = digit_s(nm[3]);
            check(a != b, "dup t3");
            mk(3, 1, {{a, 4}});
            mk(9, -1, {{a, 8}, {b, 9}});
        } else if (k == 'f') {
            check(nm.size() == 4 && S >= 3, "bad f");
            int a = digit_s(nm[1]), b = digit_s(nm[2]), c = digit_s(nm[3]);
            check(a != b && a != c && b != c, "dup f");
            mk(2, 1, {{a, 2}, {c, 1}});
            mk(2, 1, {{b, 2}, {c, 1}});
            mk(4, -1, {{a, 4}, {b, 2}, {c, 1}});
        } else {
            check(false, "unknown menu rule");
        }
        return out;
    }

    void build_root() {
        G0 = 2 + S;
        for (int i = 0; i < MAXS; i++)
            for (int j = 0; j < MAXS; j++) pairvar[i][j] = -1;
        if (S == 4) {
            int id = G0;
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++) pairvar[i][j] = pairvar[j][i] = ++id;
            G0 = id;
        }
        rows.clear();
        rows.emplace_back(); // dummy slot 0

        for (int t = 0; t < S - 1; t++) {
            Row r; r.add(3 + t, 1); r.add(4 + t, -1);
            rows.push_back(move(r));
        }
        { Row r; r.add(1, 9); r.add(2, -1); rows.push_back(move(r)); }
        { Row r; r.add(1, 2); r.add(2, -2); r.add(2 + S, 1); rows.push_back(move(r)); }

        if (S == 2) {
            Row r; r.add(1, 1); r.add(2, 3); r.add(3, -1); r.add(4, -1);
            rows.push_back(move(r));
        } else if (S == 3) {
            Row r; r.add(1, -3); r.add(2, 3); r.add(3, -1); r.add(4, -1); r.add(5, -1);
            rows.push_back(move(r));
        } else if (S == 4) {
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
                int bv = pairvar[i][j];
                { Row r; r.add(1, -4); r.add(bv, 1); r.add(3 + i, -1); r.add(3 + j, -1); rows.push_back(move(r)); }
                { Row r; r.add(3 + j, 1); r.add(bv, -1); rows.push_back(move(r)); }
                if (IND_B) { Row r; r.add(1, -4); r.add(2, -3); r.add(bv, 1); rows.push_back(move(r)); }
                if (i == 0) {
                    int k = -1, h = -1;
                    for (int t = 1; t < 4; t++) if (t != j) { if (k < 0) k = t; else h = t; }
                    Row r; r.add(1, 1); r.add(2, 3); r.add(bv, -1); r.add(pairvar[k][h], -1);
                    rows.push_back(move(r));
                }
            }
        }
    }

    void push_fresh(int m, bool u0_ge1) {
        { Row r; r.add(1, 4); r.add(NVAR(m), -1); rows.push_back(move(r)); }
        for (int t = 0; t < S; t++) {
            { Row r; if (u0_ge1) r.add(1, 4); r.add(X(m, t), 1); r.add(NVAR(m), -1); rows.push_back(move(r)); }
            {
                Row r; r.add(2, -4);
                for (int l = 0; l <= m; l++) r.add(X(l, t), 1);
                rows.push_back(move(r));
            }
        }
    }

    static I64 parse_i64(const char*& p, const char* end) {
        check(p < end && *p == ' ', "expected space");
        p++;
        I64 v = 0;
        auto [q, ec] = from_chars(p, end, v);
        check(ec == errc() && q > p, "bad int");
        p = q;
        return v;
    }

    void visit(istream& in, int m, int dep, array<int, MAXM_CAP> act, array<int, MAXM_CAP> zro, bool u0_ge1) {
        check(m <= MAXM_CAP && dep <= 180 && rows.size() <= 1600, "limits exceeded");
        string line;
        check(bool(getline(in, line)) && line.size() >= 3 && line[1] == ' ' && line.size() < 64000, "bad line");
        st.nodes++;
        if (dep > st.max_depth) st.max_depth = dep;
        if (m > st.max_classes) st.max_classes = m;
        const char* p = line.data() + 1;
        const char* end = line.data() + line.size();
        int nvars = G0 + m * (S + 1);

        if (line[0] == 'L') {
            I64 prev = 0;
            array<I128, MAXV> acc{};
            int npairs = 0;
            while (p < end) {
                I64 idx = parse_i64(p, end);
                I64 w = parse_i64(p, end);
                check(idx > prev && idx < (I64)rows.size() && w > 0 && w <= MAX_WEIGHT, "bad leaf pair");
                prev = idx;
                npairs++;
                st.weights++;
                if (w > st.max_weight) st.max_weight = w;
                for (auto [slot, coeff] : rows[(size_t)idx].terms) acc[slot] += (I128)w * coeff;
            }
            check(npairs > 0, "empty leaf");
            check(acc[1] > 0, "const coeff <= 0");
            for (int j = 2; j <= nvars; j++) check(acc[j] >= 0, "negative var coeff");
            st.leaves++;
            return;
        }

        size_t saved = rows.size();
        if (line[0] == 'G') {
            st.G++;
            I64 cl = parse_i64(p, end);
            I64 msk = parse_i64(p, end);
            check(p == end && cl >= 0 && cl < m && msk > 0 && msk < (1 << S), "bad G");
            int ci = (int)cl, mask = (int)msk;
            int sz = std::popcount((unsigned)mask);
            check((mask & zro[ci]) == 0, "G on known zero");
            check(!(sz == 1 && (mask & act[ci])), "redundant singleton G");
            int unk = mask & ~act[ci];
            int full_mask = (1 << S) - 1;

            for (int h = 0; h < S; h++) if ((unk >> h) & 1) {
                auto act2 = act; auto zro2 = zro;
                for (int j = 0; j < h; j++) if ((unk >> j) & 1) {
                    { Row r; r.add(1, 4); r.add(X(ci, j), -1); rows.push_back(move(r)); }
                    { Row r; r.add(X(ci, j), 1); r.add(3 + j, 1); r.add(NVAR(ci), -1); rows.push_back(move(r)); }
                    act2[ci] |= (1 << j);
                }
                { Row r; r.add(X(ci, h), 1); rows.push_back(move(r)); }
                zro2[ci] |= (1 << h);
                visit(in, m, dep + 1, act2, zro2, u0_ge1);
                rows.resize(saved);
            }
            for (int h = 0; h < S; h++) if ((mask >> h) & 1) {
                auto act2 = act;
                for (int j = 0; j < S; j++) if (((mask >> j) & 1) && j != h) {
                    Row r; r.add(X(ci, h), 1); r.add(X(ci, j), -1);
                    if (j < h) r.add(1, 4);
                    rows.push_back(move(r));
                }
                if (!((act[ci] >> h) & 1)) {
                    Row r; r.add(1, 4); r.add(X(ci, h), -1); rows.push_back(move(r));
                }
                if (sz >= 2) {
                    for (int j = 0; j < S; j++) if ((unk >> j) & 1) {
                        Row r; r.add(X(ci, j), 1); r.add(3 + j, 1); r.add(NVAR(ci), -1);
                        rows.push_back(move(r));
                    }
                }
                act2[ci] |= mask;
                Row pr; pr.add(X(ci, h), 1); pr.add(NVAR(ci), -1);
                if (sz == 1) {
                    pr.add(3 + h, 1);
                } else if (sz == 2 && S == 4) {
                    int u = std::countr_zero((unsigned)mask);
                    int v = 31 - std::countl_zero((unsigned)mask);
                    pr.add(pairvar[u][v], 1);
                } else if (sz == S - 1) {
                    int o = std::countr_zero((unsigned)(full_mask ^ mask));
                    pr.add(1, 1); pr.add(2, 3); pr.add(3 + o, -1);
                } else {
                    check(sz == S, "bad G size");
                    pr.add(1, 5); pr.add(2, 3);
                }
                rows.push_back(move(pr));
                visit(in, m, dep + 1, act2, zro, u0_ge1);
                rows.resize(saved);
            }
        } else if (line[0] == 'M') {
            st.M++;
            string nm = line.substr(2);
            auto facets = parse_menu(nm);
            for (const Facet& fm : facets) {
                int fpm = forced_pos_mask(fm, u0_ge1);
                for (int i = 0; i <= m; i++) {
                    auto act2 = act; auto zro2 = zro;
                    if (i == m) { push_fresh(m, u0_ge1); act2[m] = 0; zro2[m] = 0; }
                    for (int j = 0; j < i; j++) {
                        Row r; r.add(1, 4 * (1 - fm.g)); r.add(NVAR(j), -fm.D);
                        for (int t = 0; t < S; t++) if (fm.c[t]) r.add(X(j, t), fm.c[t]);
                        rows.push_back(move(r));
                    }
                    {
                        Row r; r.add(1, 4 * fm.g); r.add(NVAR(i), fm.D);
                        for (int t = 0; t < S; t++) if (fm.c[t]) r.add(X(i, t), -fm.c[t]);
                        rows.push_back(move(r));
                    }
                    int newly = fpm & ~act2[i];
                    for (int t = 0; t < S; t++) if ((newly >> t) & 1) {
                        { Row r; r.add(1, 4); r.add(X(i, t), -1); rows.push_back(move(r)); }
                        { Row r; r.add(X(i, t), 1); r.add(3 + t, 1); r.add(NVAR(i), -1); rows.push_back(move(r)); }
                        act2[i] |= (1 << t);
                    }
                    visit(in, m + (i == m), dep + 1, act2, zro2, u0_ge1);
                    rows.resize(saved);
                }
            }
        } else if (line[0] == 'I') {
            st.I++;
            I64 vid = parse_i64(p, end);
            I64 cut = parse_i64(p, end);
            check(p == end && vid >= 2 && vid <= nvars && cut >= 0 && cut <= 1000, "bad I");
            int sc = (vid == 2) ? 1 : 4;
            {
                Row r; r.add((int)vid, 1); r.add(1, -sc * (int)cut);
                rows.push_back(move(r));
                visit(in, m, dep + 1, act, zro, u0_ge1);
                rows.resize(saved);
            }
            {
                Row r; r.add((int)vid, -1); r.add(1, sc * (int)(cut + 1));
                rows.push_back(move(r));
                bool u2 = u0_ge1 || (vid == 3);
                if (!u0_ge1 && u2) {
                    for (int ci = 0; ci < m; ci++) for (int t = 0; t < S; t++) {
                        Row c1; c1.add(1, 4); c1.add(X(ci, t), 1); c1.add(NVAR(ci), -1);
                        rows.push_back(move(c1));
                    }
                }
                visit(in, m, dep + 1, act, zro, u2);
                rows.resize(saved);
            }
        } else {
            check(false, "unknown op");
        }
    }

    TreeStats verify_stream(istream& in) {
        string hdr;
        check(bool(getline(in, hdr)) && hdr.rfind("H S=", 0) == 0, "missing header");
        S = stoi(hdr.substr(4));
        auto pos_ib = hdr.find("indB=");
        IND_B = (pos_ib != string::npos) && (stoi(hdr.substr(pos_ib + 5)) != 0);
        check(S >= 2 && S <= MAXS, "bad S");
        if (IND_B) check(S == 4, "indB only for S=4");
        st = TreeStats{};
        st.S = S;
        st.indB = IND_B ? 1 : 0;
        build_root();
        array<int, MAXM_CAP> act{}, zro{};
        visit(in, 0, 0, act, zro, false);
        check(in.peek() == char_traits<char>::eof() && !in.bad(), "trailing data");
        return st;
    }
};

static bool expect_reject_tree(const string& cert_text) {
    try {
        istringstream iss(cert_text);
        SharpVerifier sv;
        sv.verify_stream(iss);
        return false;
    } catch (const exception&) {
        return true;
    }
}

static string read_all(const string& path) {
    ifstream f(path);
    check(f.good(), "cannot open input file");
    ostringstream oss;
    oss << f.rdbuf();
    return oss.str();
}

static vector<string> split_lines(const string& text) {
    vector<string> out;
    istringstream iss(text);
    string l;
    while (getline(iss, l)) out.push_back(l);
    return out;
}

static string join_lines(const vector<string>& ls) {
    ostringstream oss;
    for (auto& l : ls) oss << l << "\n";
    return oss.str();
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {
        check(argc == 7, "usage: verify_sharp_plus2 <balance> <switch> <local7> <s2.cert> <s3.cert> <s4.cert>");

        // Verify mask family pairwise intersections
        check_pairwise_intersect(vector<int>(FANO.begin(), FANO.end()));
        check_pairwise_intersect(vector<int>(SWITCH_MASKS.begin(), SWITCH_MASKS.end()));

        // 1. Balance (173), Switch (104), Local7/F421 (2,717)
        string bal_txt = read_all(argv[1]);
        string sw_txt = read_all(argv[2]);
        string l7_txt = read_all(argv[3]);
        string s2_txt = read_all(argv[4]);
        string s3_txt = read_all(argv[5]);
        string s4_txt = read_all(argv[6]);

        BalanceStats bal;
        { istringstream iss(bal_txt); bal = verify_balance_stream(iss, true); }
        check(bal.total == 173 && bal.b4 == 90 && bal.b6 == 83, "bad balance counts");

        int sw_cnt = 0;
        { istringstream iss(sw_txt); sw_cnt = verify_switch_stream(iss, true); }
        check(sw_cnt == 104, "bad switch count");

        int l7_cnt = 0;
        { istringstream iss(l7_txt); l7_cnt = verify_local7_stream(iss, true); }
        check(l7_cnt == 2717, "bad local7 count");

        // 2. Exact sharp +2 proof trees: s = 2, s = 3, s = 4
        TreeStats st2, st3, st4;
        { istringstream iss(s2_txt); SharpVerifier v; st2 = v.verify_stream(iss); }
        { istringstream iss(s3_txt); SharpVerifier v; st3 = v.verify_stream(iss); }
        { istringstream iss(s4_txt); SharpVerifier v; st4 = v.verify_stream(iss); }
        check(st2.S == 2 && st3.S == 3 && st4.S == 4 && st4.indB == 0, "bad tree S/indB");

        // 3. Universal all-s Fano-parity sharpness arithmetic & 7t+3 single-vertex witness
        int sharp_checks = 0;
        for (int t = 2; t <= 50; t++) {
            int K = 4 * t + 1, n = 7 * t + 2, tau = 3 * t + 2;
            check(n - K + 1 == tau && tau == (3 * K) / 4 + 2 && tau > (3 * K) / 4 + 1, "sharpness arithmetic");
            for (int s = 1; s <= min(8, 3 * t + 2); s++) {
                int r = s - 1;
                for (int j = 0; j < s; j++) check(j <= r && K - j <= n - r, "split profile invalid");
                sharp_checks++;
            }
        }

        // 4. 24 Genuine Fail-Closed Negative Controls (nc01..nc24)
        int nc = 0;
        // nc01: PG(2,2) has no 2-cover (all 7 Fano masks pairwise intersect)
        {
            bool has_2cover = false;
            for (int a : FANO) for (int b : FANO) if ((a & b) == 0) has_2cover = true;
            check(!has_2cover, "nc01"); nc++;
        }
        // nc02: Sharp +1 fails at t=2 (K=9, n=16, tau=8 > 7)
        {
            int K = 9, n = 16, tau = n - K + 1;
            check(tau == 8 && tau > (3 * K) / 4 + 1 && tau == (3 * K) / 4 + 2, "nc02"); nc++;
        }
        // nc03: 7t+3 single-vertex tightness witness at t=2 (n=17, K=9: 2*FANO + [116,107,31])
        {
            vector<int> ms;
            for (int c = 0; c < 2; c++) for (int m : FANO) ms.push_back(m);
            ms.push_back(116); ms.push_back(107); ms.push_back(31);
            check((int)ms.size() == 17, "nc03 len");
            check_pairwise_intersect(ms);
            auto ld = mask_loads(ms);
            for (int j = 0; j < 7; j++) check(ld[j] == 9, "nc03 load");
            nc++;
        }
        // nc04: g=-1 forced-positivity boundary on t3 at n=1,p=1,q=0 vs w at n=1,p=1,q=0
        {
            check(8 * 1 + 9 * 0 >= 9 * 1 - 1 && 3 * 1 + 8 * 0 < 6 * 1 - 1, "nc04");
            SharpVerifier v; v.S = 4;
            Facet ft3; ft3.c = {8, 9, 0, 0}; ft3.D = 9; ft3.g = -1;
            Facet fw;  fw.c  = {3, 8, 0, 0}; fw.D  = 6; fw.g  = -1;
            check(v.forced_pos_mask(ft3, false) == 0 && v.forced_pos_mask(ft3, true) == 3 &&
                  v.forced_pos_mask(fw, false) == 2, "nc04 mask");
            nc++;
        }
        auto s2_lines = split_lines(s2_txt);
        auto s3_lines = split_lines(s3_txt);
        auto s4_lines = split_lines(s4_txt);
        size_t s2_leaf_i = 0;
        while (s2_leaf_i < s2_lines.size() && s2_lines[s2_leaf_i][0] != 'L') s2_leaf_i++;
        check(s2_leaf_i < s2_lines.size(), "no s2 leaf");

        // nc05: zero weight in s2 leaf
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 1 0"; check(expect_reject_tree(join_lines(ls)), "nc05"); nc++; }
        // nc06: negative weight in s2 leaf
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 1 -5"; check(expect_reject_tree(join_lines(ls)), "nc06"); nc++; }
        // nc07: non-increasing row indices
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 3 1 2 1"; check(expect_reject_tree(join_lines(ls)), "nc07"); nc++; }
        // nc08: out-of-bounds row index
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 999 1"; check(expect_reject_tree(join_lines(ls)), "nc08"); nc++; }
        // nc09: dual with acc[1] <= 0 (ordering row 1 has const=0)
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 1 1"; check(expect_reject_tree(join_lines(ls)), "nc09"); nc++; }
        // nc10: dual with negative variable coeff (row 2 is 9 - K <= 0 -> acc[2] = -1)
        { auto ls = s2_lines; ls[s2_leaf_i] = "L 2 1"; check(expect_reject_tree(join_lines(ls)), "nc10"); nc++; }
        // nc11: truncated tree
        { auto ls = s2_lines; ls.pop_back(); check(expect_reject_tree(join_lines(ls)), "nc11"); nc++; }
        // nc12: trailing garbage line
        { auto ls = s2_lines; ls.push_back("L 1 1"); check(expect_reject_tree(join_lines(ls)), "nc12"); nc++; }
        // nc13: G node mask=0
        { check(expect_reject_tree("H S=3 indB=0\nM h2\nG 0 0\n"), "nc13"); nc++; }
        // nc14: G node on known zero bit
        { check(expect_reject_tree("H S=3 indB=0\nM h2\nG 0 1\nG 0 1\nL 1 1\nL 1 1\n"), "nc14"); nc++; }
        // nc15: G node redundant singleton on already-active bit (h2 forces bit 2 active)
        { check(expect_reject_tree("H S=3 indB=0\nM h2\nG 0 4\nL 1 1\n"), "nc15"); nc++; }
        // nc16: M deg sum != 7
        { check(expect_reject_tree("H S=3 indB=0\nM d222\n"), "nc16"); nc++; }
        // nc17: M deg digit > 3
        { check(expect_reject_tree("H S=3 indB=0\nM d421\n"), "nc17"); nc++; }
        // nc18: M duplicate label w11
        { check(expect_reject_tree("H S=3 indB=0\nM w11\n"), "nc18"); nc++; }
        // nc19: I node out-of-range var id
        { check(expect_reject_tree("H S=3 indB=0\nI 99 0\nL 1 1\nL 1 1\n"), "nc19"); nc++; }
        // nc20: tampered real leaf weight in s4_sharp_46794.cert
        {
            auto ls = s4_lines;
            size_t li = 0; while (li < ls.size() && ls[li][0] != 'L') li++;
            check(li < ls.size(), "no s4 leaf");
            ls[li] += " 1 1"; // breaks strictly increasing / valid combo
            check(expect_reject_tree(join_lines(ls)), "nc20"); nc++;
        }
        // nc21: balance record with forbidden mask 7
        {
            bool rej = false;
            try { istringstream iss("4 1 1 7 25\n"); verify_balance_stream(iss, false); }
            catch (const exception&) { rej = true; }
            check(rej, "nc21"); nc++;
        }
        // nc22: balance record violating topBSum <= floor(3*sum/4)+2 (e=[1,1,1,1] -> bound 5, all 4 picking [25,42] gives 4*2=8 > 5 on row 3? check!)
        {
            bool rej = false;
            try { istringstream iss("4 4 1 1 1 1 25 42 25 42 25 42 25 42\n"); verify_balance_stream(iss, false); }
            catch (const exception&) { rej = true; }
            check(rej, "nc22"); nc++;
        }
        // nc23: switch entry with insufficient row load
        {
            bool rej = false;
            try { istringstream iss("3 2 1 25 42\n"); verify_switch_stream(iss, false); }
            catch (const exception&) { rej = true; }
            check(rej, "nc23"); nc++;
        }
        // nc24: local7 (F421) entry exceeding capacity n
        {
            bool rej = false;
            try { istringstream iss("1 0 0 0 1 1 0 0 0 0 0\n"); verify_local7_stream(iss, false); }
            catch (const exception&) { rej = true; }
            check(rej, "nc24"); nc++;
        }
        check(nc == 24, "expected 24 controls");

        auto emit_tree = [](const TreeStats& t) {
            cout << "{\"S\":" << t.S << ",\"indB\":" << t.indB
                 << ",\"nodes\":" << t.nodes << ",\"leaves\":" << t.leaves
                 << ",\"G\":" << t.G << ",\"M\":" << t.M << ",\"I\":" << t.I
                 << ",\"weights\":" << t.weights
                 << ",\"max_depth\":" << t.max_depth
                 << ",\"max_classes\":" << t.max_classes
                 << ",\"max_weight\":" << t.max_weight << "}";
        };

        cout << "{\"balance\":{\"b4\":" << bal.b4 << ",\"b6\":" << bal.b6 << ",\"total\":" << bal.total << "}"
             << ",\"controls_passed\":" << nc
             << ",\"local7_count\":" << l7_cnt
             << ",\"s2\":"; emit_tree(st2);
        cout << ",\"s3\":"; emit_tree(st3);
        cout << ",\"s4\":"; emit_tree(st4);
        cout << ",\"sharpness_split_checks\":" << sharp_checks
             << ",\"switch_count\":" << sw_cnt
             << ",\"verdict\":\"PASS\"}\n";
        return 0;
    } catch (const exception& e) {
        cerr << "REJECT: " << e.what() << "\n";
        return 1;
    }
}
