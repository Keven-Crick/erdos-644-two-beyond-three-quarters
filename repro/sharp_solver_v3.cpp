// Copyright (c) 2026 Keven Crick
// SPDX-License-Identifier: Apache-2.0
// High-Compression C++20 Exact-Integer Structural Compression Engine for the
// EXACT SHARP +2 Fixed-Orbit P_7 Theorem (tau(H) <= floor(3K/4) + 2, s in {2, 3, 4}).
// Uses structural compression primitives: forced-positivity M-facet propagation (exact for g=1 and g=-1),
// active-aware G-branching, superlinear strong branching (gap_c / gap_p)^alpha,
// Farkas UNSAT-core backjump hoisting, and exact __int128 / BigInt Bareiss leaf extraction.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;

static constexpr int MAXS = 4;
static constexpr int MAXM_CAP = 18;
static constexpr int W = 136; // max LP vars (slot 1 = z=1/K, slot 2 = delta, slots 3.. = V_3..V_nv)
static constexpr int H = 1600;
static constexpr double EPS = 1e-7;
static constexpr double SOLVE_EPS = 1e-10;
double OPT_Z_WEIGHT = 0.02; // objective = delta + OPT_Z_WEIGHT * z

using Z = long long;
using I128 = __int128;

struct Facet {
    array<int, MAXS> c{};
    int D = 0;
    int g = 1;
    bool operator<(const Facet& o) const {
        if (D != o.D) return D < o.D;
        if (g != o.g) return g < o.g;
        return c < o.c;
    }
    bool operator==(const Facet& o) const {
        return D == o.D && g == o.g && c == o.c;
    }
};

int S = 4;
int G0 = 0; // verifier global slots (1=const, 2=K, 3..2+S=4u, 7..12=4b if S==4)
int pairvar[MAXS][MAXS];
int MAXM = 15;
long long STOP_NODES = 5000000;
bool OPT_FORCE_HEAVY = true;
bool OPT_BACKJUMP = true;
bool OPT_UNFILTERED_M = false;
bool OPT_INDUCTIVE_B = false;
bool OPT_EARLY_I = false;
bool OPT_ROOT_U0 = false;
int OPT_LOOKAHEAD_CAP = 200;
double OPT_GAP_WEIGHT = 200.0;
double OPT_GAP_EXP = 2.8;
int OPT_G_LIMIT = 20;
double OPT_TOT_WEIGHT = 0.02;
double OPT_G_PENALTY = 0.0;
bool OPT_M_FIRST = false;
bool OPT_NO_D = false;
vector<int> OPT_ONLY_HEAVY;
string CERT_OUT = "";

// Verifier slot indices (1-indexed, identical to sharp_verify.cpp):
//   1: const, 2: K, 3..2+S: 4u, 7..12: 4b (if S==4), G0+1 + i*(S+1) + t: 4x, +S: 4n
inline int VX(int i, int t) { return G0 + 1 + i * (S + 1) + t; }
inline int VNVAR(int i) { return G0 + 1 + i * (S + 1) + S; }

// LP variable indices (1-indexed):
//   1: z = 1/K
//   2: delta >= 0 (excess on cover rows: 4*tau >= (3 + delta)*K + 9)
//   3..nv: V_j = v_j / K (exact same index j as verifier slot j >= 3!)
// A verifier row r is: r[1]*1 + r[2]*K + sum_{j>=3} r[j]*v_j <= 0 (with cover flag r.cov in {0, 1}).
// In the LP (divided by K):
//   r[1]*z + r.cov*delta + sum_{j>=3} r[j]*V_j <= -r[2].

struct SRow {
    int a[W] = {}; // a[1]=const, a[2]=K, a[3..]=var coeffs
    int cov = 0;   // 1 if this row carries +delta in the hybrid LP
    int& operator[](int j) { return a[j]; }
    int operator[](int j) const { return a[j]; }
};

struct Row {
    double a[W] = {};
    double& operator[](int j) { return a[j]; }
    double operator[](int j) const { return a[j]; }
};

struct LP {
    int nv = 0, nc = 0, infeas_row = 0;
    int B[H] = {};
    int N[W] = {};
    int idx[H + W] = {};
    Row r[H];

    // Initialize LP maximizing (c_z * x_1 + c_d * x_2) subject to x_1 <= 1.0, x_2 <= 4.0 (dummy upper bounds!)
    void init(int init_nv, double c_z, double c_d) {
        nv = init_nv;
        nc = 0;
        for (int j = 1; j <= nv; j++) {
            N[j] = j;
            idx[j] = -j;
            r[0][j] = 0.0;
        }
        r[0][0] = 0.0;
        // Dummy bound 1: x_1 <= 1.0 (never tight since 9*x_1 <= 1 => x_1 <= 1/9)
        if (c_z > 0.0) {
            nc++;
            B[nc] = 1; idx[1] = nc;
            N[1] = W + nc; idx[W + nc] = -1;
            fill_n(r[nc].a, nv + 1, 0.0);
            r[nc][0] = 1.0; r[nc][1] = 1.0;
            r[0][0] += c_z * 1.0;
            r[0][1] = c_z;
        }
        // Dummy bound 2: x_2 <= 4.0 (never tight since tau <= K => delta <= 1)
        if (c_d > 0.0) {
            nc++;
            B[nc] = 2; idx[2] = nc;
            N[2] = W + nc; idx[W + nc] = -2;
            fill_n(r[nc].a, nv + 1, 0.0);
            r[nc][0] = 4.0; r[nc][2] = 1.0;
            r[0][0] += c_d * 4.0;
            r[0][2] = c_d;
        }
    }

    void copy_from(const LP& p) {
        nv = p.nv;
        nc = p.nc;
        memcpy(B, p.B, (nc + 1) * sizeof(int));
        memcpy(N, p.N, (nv + 1) * sizeof(int));
        memcpy(idx, p.idx, (W + nc + 1) * sizeof(int));
        for (int i = 0; i <= nc; i++) memcpy(r[i].a, p.r[i].a, (nv + 1) * sizeof(double));
    }

    void expand() {
        for (int j = 0; j < S + 1; j++) {
            ++nv;
            assert(nv < W);
            idx[nv] = -nv;
            N[nv] = nv;
            for (int i = 0; i <= nc; i++) r[i][nv] = 0.0;
        }
    }

    inline void term(Row& u, int j, double v) {
        if (v == 0.0) return;
        int k = idx[j];
        if (k < 0) {
            u[-k] += v;
        } else {
            u[0] -= v * r[k][0];
            for (int l = 1; l <= nv; l++) u[l] -= v * r[k][l];
        }
    }

    // Add real row: raw[1]*x_1 + (use_delta ? raw.cov : 0)*x_2 + sum_{j>=3} raw[j]*x_j <= -raw[2]
    void add(const SRow& raw, bool use_delta) {
        ++nc;
        assert(nc < H);
        Row& u = r[nc];
        fill_n(u.a, nv + 1, 0.0);
        u[0] = (double)(-raw[2]);
        if (raw[1]) term(u, 1, (double)raw[1]);
        if (use_delta && raw.cov) term(u, 2, (double)raw.cov);
        for (int j = 3; j <= nv; j++) if (raw[j]) term(u, j, (double)raw[j]);
        idx[W + nc] = nc;
        B[nc] = W + nc;
    }

    void pivot(int i, int j) {
        double inv = 1.0 / r[i][j];
        r[i][j] = 1.0;
        for (int k = 0; k <= nv; k++) r[i][k] *= inv;
        for (int l = 0; l <= nc; l++) if (l != i) {
            double w = r[l][j];
            if (fabs(w) < 1e-12) continue;
            r[l][j] = 0.0;
            for (int k = 0; k <= nv; k++) r[l][k] -= w * r[i][k];
        }
        for (int k = 1; k <= nv; k++) if (r[0][k] < 0.0 && r[0][k] > -1e-9) r[0][k] = 0.0;
        swap(B[i], N[j]);
        idx[B[i]] = i;
        idx[N[j]] = -j;
    }

    // Returns: 0 if obj <= SOLVE_EPS, 1 if primal feasible with obj > SOLVE_EPS, -2 if primal infeasible, -1 if iter limit
    int solve_status(int max_it = 6000) {
        for (int it = 0; it < max_it; it++) {
            if (r[0][0] <= SOLVE_EPS) return 0;
            int i = 0;
            for (int l = 1; l <= nc; l++) {
                if (r[l][0] < -1e-9 && (!i || (it < 120 ? r[l][0] < r[i][0] : B[l] < B[i]))) i = l;
            }
            if (!i) return 1;
            int j = 0;
            for (double ptol : {1e-7, 1e-10}) {
                for (int k = 1; k <= nv; k++) if (r[i][k] < -ptol) {
                    if (!j) { j = k; continue; }
                    double a = max(0.0, r[0][k]) / (-r[i][k]);
                    double b = max(0.0, r[0][j]) / (-r[i][j]);
                    if (a < b - 1e-12 || (fabs(a - b) <= 1e-12 && N[k] < N[j])) j = k;
                }
                if (j) break;
            }
            if (!j) { infeas_row = i; return -2; }
            pivot(i, j);
        }
        return -1;
    }

    int solve_perturbed(int seed, int max_it = 30000) {
        for (int k = 1; k <= nv; k++) {
            double eps_k = 1e-9 * (1.0 + (double)(((k * 7919 + seed * 104729) % 1009) + 1) / 1009.0);
            r[0][k] = max(0.0, r[0][k]) + eps_k;
        }
        return solve_status(max_it);
    }

    inline double val(int j) const {
        int k = idx[j];
        return k > 0 ? r[k][0] : 0.0;
    }
};

struct Menu {
    string name;
    vector<Facet> facets;
    vector<int> facet_ids;
};

vector<Menu> menu;
vector<Facet> unique_facets;
map<Facet, int> facet_to_id;

Facet make_facet(int D, int g, const vector<pair<int, int>>& ts) {
    Facet f; f.D = D; f.g = g;
    for (auto [t, w] : ts) f.c[t] += w;
    return f;
}

int forced_pos_mask(const Facet& fm, bool u0_ge1) {
    int sumc = 0;
    for (int t = 0; t < S; t++) sumc += fm.c[t];
    int lim = (u0_ge1 && fm.D + fm.g >= 1) ? fm.D : (fm.D + min(0, fm.g - 1));
    int mask = 0;
    for (int t = 0; t < S; t++) {
        if (fm.c[t] > 0 && sumc - fm.c[t] <= lim) mask |= (1 << t);
    }
    return mask;
}

void init_menu() {
    G0 = 2 + S;
    memset(pairvar, 0, sizeof(pairvar));
    if (S == 4) {
        int id = G0;
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++)
                pairvar[i][j] = pairvar[j][i] = ++id;
        G0 = id;
    }
    set<vector<Facet>> seen;
    auto add_rule = [&](const string& name, vector<Facet> v) {
        // Keep exact verifier facet ordering (do NOT sort v!)
        vector<Facet> key = v;
        sort(key.begin(), key.end());
        if (seen.insert(key).second) {
            Menu m;
            m.name = name;
            m.facets = v;
            for (auto& fm : v) {
                auto it = facet_to_id.find(fm);
                int id;
                if (it == facet_to_id.end()) {
                    id = (int)unique_facets.size();
                    unique_facets.push_back(fm);
                    facet_to_id[fm] = id;
                } else id = it->second;
                m.facet_ids.push_back(id);
            }
            menu.push_back(move(m));
        }
    };

    for (int i = 0; i < S; i++) add_rule("h" + to_string(i), {make_facet(2, 1, {{i, 3}})});

    for (int i = 0; i < S; i++) for (int j = 0; j < S; j++) if (i != j) {
        string ij = to_string(i) + to_string(j);
        add_rule("p" + ij, {make_facet(5, 1, {{i, 6}, {j, 5}})});
        add_rule("t3" + ij, {make_facet(3, 1, {{i, 4}}), make_facet(9, -1, {{i, 8}, {j, 9}})});
        add_rule("w" + ij, {make_facet(3, 1, {{i, 3}, {j, 2}}), make_facet(6, -1, {{i, 3}, {j, 8}})});
    }

    if (S >= 3) {
        for (int i = 0; i < S; i++)
            for (int j = 0; j < S; j++) if (j != i)
                for (int k = 0; k < S; k++) if (k != i && k != j) {
                    string ijk = to_string(i) + to_string(j) + to_string(k);
                    add_rule("f" + ijk, {
                        make_facet(2, 1, {{i, 2}, {k, 1}}),
                        make_facet(2, 1, {{j, 2}, {k, 1}}),
                        make_facet(4, -1, {{i, 4}, {j, 2}, {k, 1}})
                    });
                }
    }

    {
        array<int, MAXS> c{};
        auto rec_d = [&](auto& self, int idx, int rem) -> void {
            if (idx == S) {
                if (rem == 0) {
                    string nm = "d";
                    vector<pair<int, int>> ts;
                    for (int t = 0; t < S; t++) {
                        nm += to_string(c[t]);
                        if (c[t]) ts.emplace_back(t, c[t]);
                    }
                    add_rule(nm, {make_facet(3, 1, ts)});
                }
                return;
            }
            for (int v = 0; v <= min(3, rem); v++) {
                c[idx] = v;
                self(self, idx + 1, rem - v);
            }
        };
        rec_d(rec_d, 0, 7);
    }

    auto prio = [](char c) {
        switch (c) {
            case 'h': return 0;
            case 'p': return 1;
            case 't': return 2;
            case 'w': return 3;
            case 'd': return 4;
            case 'f': return 5;
            default: return 6;
        }
    };
    stable_sort(menu.begin(), menu.end(), [&](const Menu& a, const Menu& b) {
        if (a.facets.size() != b.facets.size()) return a.facets.size() < b.facets.size();
        return prio(a.name[0]) < prio(b.name[0]);
    });
}

SRow source_rows[H]; // 1-indexed matching sharp_verify.cpp rows[1..num_source]!
int num_source = 0;
int K9_ROW_IDX = 0;  // index of `9 - K <= 0` in source_rows!

void push_row(LP& l, const SRow& raw) {
    ++num_source;
    assert(num_source < H);
    source_rows[num_source] = raw;
    l.add(raw, true);
}

void build_base(LP& l) {
    l.init(G0, OPT_Z_WEIGHT, 1.0); // 2 dummy rows at LP slots 1, 2 -> real row k is at LP slot k + 2!
    num_source = 0;

    for (int t = 0; t < S - 1; t++) {
        SRow r; r[3 + t] = 1; r[4 + t] = -1;
        push_row(l, r);
    }
    {
        SRow r; r[1] = 9; r[2] = -1;
        push_row(l, r);
        K9_ROW_IDX = num_source;
    }
    {
        SRow r; r[1] = 2; r[2] = -2; r[2 + S] = 1;
        push_row(l, r);
    }
    if (S == 2) {
        SRow r; r[1] = 1; r[2] = 3; r[3] = -1; r[4] = -1; r.cov = 1;
        push_row(l, r);
    } else if (S == 3) {
        SRow r; r[1] = -3; r[2] = 3; r[3] = -1; r[4] = -1; r[5] = -1; r.cov = 1;
        push_row(l, r);
    } else if (S == 4) {
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            int bv = pairvar[i][j];
            { SRow r; r[1] = -4; r[bv] = 1; r[3 + i] = -1; r[3 + j] = -1; push_row(l, r); }
            { SRow r; r[3 + j] = 1; r[bv] = -1; push_row(l, r); }
            if (OPT_INDUCTIVE_B) { SRow r; r[1] = -4; r[2] = -3; r[bv] = 1; push_row(l, r); }
            if (i == 0) {
                int k = -1, h = -1;
                for (int t = 1; t < 4; t++) if (t != j) { if (k < 0) k = t; else h = t; }
                SRow r; r[1] = 1; r[2] = 3; r[bv] = -1; r[pairvar[k][h]] = -1; r.cov = 1;
                push_row(l, r);
            }
        }
    }
}

struct ProofNode {
    char kind = 0; // 'L', 'G', 'M', 'I'
    int ci = 0, mask = 0;
    int menu_idx = -1;
    int ivar = 0, icut = 0;
    vector<pair<int, Z>> leaf_combos;
    vector<unique_ptr<ProofNode>> children;
};

struct SolveRes {
    unique_ptr<ProofNode> node;
    array<uint64_t, 26> used_rows{}; // 26*64 = 1664 > H=1600
    array<int, MAXM_CAP> touched_act{};
};

inline void set_row_bit(array<uint64_t, 26>& b, int r) { b[r >> 6] |= (1ULL << (r & 63)); }
inline bool any_row_in_range(const array<uint64_t, 26>& b, int lo, int hi) {
    for (int r = lo; r <= hi; r++) if ((b[r >> 6] >> (r & 63)) & 1ULL) return true;
    return false;
}
inline void merge_res(SolveRes& dst, const SolveRes& src) {
    for (int k = 0; k < 26; k++) dst.used_rows[k] |= src.used_rows[k];
    for (int i = 0; i < MAXM_CAP; i++) dst.touched_act[i] |= src.touched_act[i];
}
inline void shift_rows_in_tree(ProofNode* nd, int cutoff, int delta) {
    if (!nd || delta == 0) return;
    if (nd->kind == 'L') {
        for (auto& [idx, w] : nd->leaf_combos) if (idx > cutoff) idx -= delta;
    } else {
        for (auto& ch : nd->children) shift_rows_in_tree(ch.get(), cutoff, delta);
    }
}
inline void shift_used_bits(array<uint64_t, 26>& b, int cutoff, int delta) {
    if (delta == 0) return;
    array<uint64_t, 26> nb{};
    for (int r = 1; r < H; r++) if ((b[r >> 6] >> (r & 63)) & 1ULL) {
        int nr = (r > cutoff) ? (r - delta) : r;
        if (nr >= 1 && nr < H) nb[nr >> 6] |= (1ULL << (nr & 63));
    }
    b = nb;
}

Z approx_denom(double a, double tol) {
    Z q = 0, prev = 1;
    double u = a;
    for (int j = 0; j < 60; j++) {
        if (u > 1e10) return 0;
        Z z = (Z)floor(u);
        if (z > 0 && q > 100000000LL / z) return 0;
        Z next = z * q + prev;
        if (next > 100000000LL) return 0;
        if (fabs(a * next - round(a * next)) <= tol * next) return next;
        prev = q; q = next;
        if (u == z) break;
        u = 1.0 / (u - z);
    }
    return 0;
}

// Exact verifier check matching sharp_verify.cpp:
// sum w_i * source_rows[i]: acc[1] > 0, acc[2..nv] >= 0!
bool verify_combos(int nv, const vector<pair<int, Z>>& combos) {
    if (combos.empty()) return false;
    I128 acc[W] = {};
    int prev = 0;
    for (auto [idx, w] : combos) {
        if (idx <= prev || idx > num_source || w <= 0 || w > 100000000000000000LL) return false;
        prev = idx;
        for (int t = 1; t <= nv; t++) acc[t] += (I128)source_rows[idx][t] * (I128)w;
    }
    if (acc[1] <= 0) return false;
    for (int t = 2; t <= nv; t++) if (acc[t] < 0) return false;
    return true;
}

// Exact BigInt for rare __int128 overflow fallback in Bareiss
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0;
    vector<uint32_t> d;
    BigInt() = default;
    BigInt(long long v) {
        if (!v) return;
        sign = v < 0 ? -1 : 1;
        unsigned long long u = v < 0 ? (unsigned long long)(-v) : (unsigned long long)v;
        while (u) { d.push_back((uint32_t)(u % BASE)); u /= BASE; }
    }
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); if (d.empty()) sign = 0; }
    bool is_zero() const { return sign == 0; }
    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; i--) if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r; r.sign = 1; size_t n = max(a.d.size(), b.d.size()); r.d.resize(n + 1, 0);
        uint64_t c = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t s = c + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            r.d[i] = (uint32_t)(s % BASE); c = s / BASE;
        }
        r.d[n] = (uint32_t)c; r.trim(); return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r; r.sign = 1; r.d.resize(a.d.size(), 0); int64_t c = 0;
        for (size_t i = 0; i < a.d.size(); i++) {
            int64_t s = (int64_t)a.d[i] - (i < b.d.size() ? b.d[i] : 0) - c;
            if (s < 0) { s += BASE; c = 1; } else c = 0;
            r.d[i] = (uint32_t)s;
        }
        r.trim(); return r;
    }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }
    BigInt operator+(const BigInt& o) const {
        if (!sign) return o;
        if (!o.sign) return *this;
        if (sign == o.sign) { BigInt r = add_abs(*this, o); r.sign = sign; return r; }
        int c = cmp_abs(*this, o);
        if (!c) return BigInt();
        if (c > 0) { BigInt r = sub_abs(*this, o); r.sign = sign; return r; }
        BigInt r = sub_abs(o, *this); r.sign = o.sign; return r;
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt operator*(const BigInt& o) const {
        if (!sign || !o.sign) return BigInt();
        BigInt r; r.sign = sign * o.sign; r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); i++) {
            uint64_t c = 0;
            for (size_t j = 0; j < o.d.size() || c; j++) {
                uint64_t cur = r.d[i + j] + (uint64_t)d[i] * (j < o.d.size() ? o.d[j] : 0) + c;
                r.d[i + j] = (uint32_t)(cur % BASE); c = cur / BASE;
            }
        }
        r.trim(); return r;
    }
    static pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        assert(!b.is_zero());
        if (cmp_abs(a, b) < 0) return {BigInt(), a};
        if (b.d.size() == 1) {
            BigInt q; q.sign = 1; q.d.resize(a.d.size(), 0); uint64_t rem = 0, bv = b.d[0];
            for (int i = (int)a.d.size() - 1; i >= 0; i--) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = (uint32_t)(cur / bv); rem = cur % bv;
            }
            q.trim(); return {q, BigInt((long long)rem)};
        }
        BigInt q, rem; q.sign = 1; q.d.assign(a.d.size(), 0);
        for (int i = (int)a.d.size() - 1; i >= 0; i--) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i]) { rem.sign = 1; rem.d.push_back(a.d[i]); }
            if (cmp_abs(rem, b) < 0) { q.d[i] = 0; continue; }
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + ((hi - lo) >> 1);
                if (cmp_abs(b * BigInt((long long)mid), rem) <= 0) { best = mid; lo = mid + 1; }
                else hi = mid - 1;
            }
            q.d[i] = best; rem = sub_abs(rem, b * BigInt((long long)best));
        }
        q.trim(); return {q, rem};
    }
    BigInt operator/(const BigInt& o) const {
        if (!sign) return BigInt();
        auto [q, r] = divmod_abs(*this, o); q.sign = q.is_zero() ? 0 : sign * o.sign; return q;
    }
    BigInt operator%(const BigInt& o) const {
        if (!sign) return BigInt();
        auto [q, r] = divmod_abs(*this, o); r.sign = r.is_zero() ? 0 : sign; return r;
    }
    static BigInt gcd(BigInt a, BigInt b) {
        if (a.sign < 0) a.sign = 1;
        if (b.sign < 0) b.sign = 1;
        while (!b.is_zero()) { BigInt r = a % b; a = move(b); b = move(r); }
        return a;
    }
    bool fits_z(Z& out) const {
        if (sign < 0) return false;
        if (!sign) { out = 0; return true; }
        I128 v = 0;
        for (int i = (int)d.size() - 1; i >= 0; i--) {
            v = v * BASE + d[i];
            if (v > 100000000000000000LL) return false;
        }
        out = (Z)v; return true;
    }
};

// Normalize/merge candidate ray or dual and augment with K9_ROW_IDX if acc[1]==0 && acc[2]>0
bool finish_combos(int nv, vector<pair<int, Z>> raw, vector<pair<int, Z>>& out) {
    if (raw.empty()) return false;
    sort(raw.begin(), raw.end());
    vector<pair<int, Z>> merged;
    for (auto [ri, w] : raw) {
        if (w <= 0 || ri < 1 || ri > num_source) return false;
        if (!merged.empty() && merged.back().first == ri) merged.back().second += w;
        else merged.emplace_back(ri, w);
    }
    Z g = 0;
    for (auto [ri, w] : merged) g = std::gcd(g, w);
    if (g > 1) for (auto& [ri, w] : merged) w /= g;

    I128 acc[W] = {};
    for (auto [ri, w] : merged) {
        if (w <= 0 || w > 100000000000000000LL) return false;
        for (int t = 1; t <= nv; t++) acc[t] += (I128)source_rows[ri][t] * (I128)w;
    }
    for (int t = 3; t <= nv; t++) if (acc[t] < 0) return false;
    if (acc[1] > 0 && acc[2] >= 0) {
        if (verify_combos(nv, merged)) { out = move(merged); return true; }
        return false;
    }
    // If acc[1] == 0 and acc[2] > 0, add +1 copy of `9 - K <= 0` (K9_ROW_IDX): acc[1]+=9, acc[2]-=1 >= 0!
    if (acc[1] == 0 && acc[2] > 0) {
        bool found = false;
        for (auto& [ri, w] : merged) if (ri == K9_ROW_IDX) { w += 1; found = true; break; }
        if (!found) { merged.emplace_back(K9_ROW_IDX, 1); sort(merged.begin(), merged.end()); }
        Z g2 = 0;
        for (auto [ri, w] : merged) g2 = std::gcd(g2, w);
        if (g2 > 1) for (auto& [ri, w] : merged) w /= g2;
        if (verify_combos(nv, merged)) { out = move(merged); return true; }
    }
    return false;
}

bool rationalize_dual(int nv, const vector<pair<int, double>>& dual, vector<pair<int, Z>>& out) {
    if (dual.empty()) return false;
    for (double tol : {1e-9, 1e-11, 1e-7, 1e-6, 1e-5, 1e-4, 1e-12}) {
        I128 scale = 1;
        for (auto [ri, a] : dual) {
            Z q = approx_denom(a, tol);
            if (!q) { scale = 0; break; }
            I128 g = scale, bq = q;
            while (bq) { I128 t = g % bq; g = bq; bq = t; }
            if (scale / g > (I128)100000000000000LL / q) { scale = 0; break; }
            scale = (scale / g) * q;
        }
        if (!scale) continue;
        vector<pair<int, Z>> combos;
        bool ok = true;
        for (auto [ri, a] : dual) {
            double prod = a * (double)scale;
            if (prod > 1e16) { ok = false; break; }
            Z w = llround(prod);
            if (w > 0) combos.emplace_back(ri, w);
        }
        if (ok && finish_combos(nv, move(combos), out)) return true;
    }
    return false;
}

// Extract exact dual from a z-only LP (c_z = 1, c_d = 0, dummy row 1 is x_1 <= 1.0, real rows start at LP slot 2)
// row_map[lp_slot] = source_rows index (0 for dummy slot 1)
bool bareiss_z_dual(const LP& l, int nv, const vector<int>& row_map,
                    vector<pair<int, Z>>& out, int& neg_row_out) {
    neg_row_out = -1;
    int id[W] = {}, t = 0, b = 0;
    for (int j = 1; j <= l.nv; j++) if (l.N[j] > W) id[t++] = l.N[j] - W;
    vector<vector<BigInt>> a(t, vector<BigInt>(t + 1));
    for (int j = 1; j <= l.nc; j++) if (l.B[j] <= l.nv) {
        int bv = l.B[j];
        for (int h = 0; h < t; h++) {
            int sr = row_map[id[h]];
            if (sr == 0) a[b][h] = BigInt(bv == 1 ? 1 : 0); // dummy row x_1 <= 1
            else a[b][h] = BigInt(bv == 2 ? 0 : source_rows[sr][bv]);
        }
        a[b++][t] = BigInt(bv == 1 ? 1 : 0);
    }
    if (t != b || t == 0) return false;
    BigInt prev(1);
    for (int i = 0; i < t; i++) {
        int p = i;
        while (p < t && a[p][i].is_zero()) p++;
        if (p == t) return false;
        if (p != i) swap(a[p], a[i]);
        BigInt piv = a[i][i];
        for (int j = 0; j < t; j++) if (j != i) {
            for (int h = 0; h <= t; h++) if (h != i) {
                a[j][h] = (a[j][h] * piv - a[j][i] * a[i][h]) / prev;
            }
            a[j][i] = BigInt(0);
        }
        prev = piv;
    }
    BigInt g(0);
    for (int j = 0; j < t; j++) if (row_map[id[j]] > 0) g = BigInt::gcd(g, a[j][t]);
    if (g.is_zero()) return false;
    vector<pair<int, Z>> exact;
    for (int i = 0; i < t; i++) {
        int sr = row_map[id[i]];
        if (sr == 0) continue;
        BigInt v = (prev.sign < 0 ? -a[i][t] : a[i][t]) / g;
        if (v.sign < 0) { neg_row_out = sr; return false; }
        Z zv = 0;
        if (!v.fits_z(zv)) return false;
        if (zv > 0) exact.emplace_back(sr, zv);
    }
    return finish_combos(nv, move(exact), out);
}

bool bareiss_primal_ray(const LP& l, int nv, const vector<int>& row_map,
                        vector<pair<int, Z>>& out, int& neg_row_out) {
    neg_row_out = -1;
    int i = l.infeas_row;
    if (i < 1 || i > l.nc) return false;

    // 1. Float rationalization of row i
    vector<pair<int, double>> raw;
    if (l.B[i] > W && row_map[l.B[i] - W] > 0) raw.emplace_back(row_map[l.B[i] - W], 1.0);
    for (int k = 1; k <= l.nv; k++) {
        if (l.N[k] > W && row_map[l.N[k] - W] > 0 && l.r[i][k] > 1e-12)
            raw.emplace_back(row_map[l.N[k] - W], l.r[i][k]);
    }
    if (rationalize_dual(nv, raw, out)) return true;

    // 2. Exact BigInt Bareiss for ray!
    int id[W] = {}, t = 0, b = 0;
    for (int j = 1; j <= l.nv; j++) if (l.N[j] > W) id[t++] = l.N[j] - W;
    vector<vector<BigInt>> a(t, vector<BigInt>(t + 1));
    int base_sr = (l.B[i] > W) ? row_map[l.B[i] - W] : -1;
    int base_var = (l.B[i] <= l.nv) ? l.B[i] : -1;
    for (int j = 1; j <= l.nc; j++) if (l.B[j] <= l.nv) {
        int bv = l.B[j];
        for (int h = 0; h < t; h++) {
            int sr = row_map[id[h]];
            if (sr == 0) a[b][h] = BigInt(bv == 1 ? 1 : 0);
            else a[b][h] = BigInt(bv == 2 ? 0 : source_rows[sr][bv]);
        }
        if (base_sr > 0) a[b][t] = BigInt(bv == 2 ? 0 : -source_rows[base_sr][bv]);
        else if (base_sr == 0) a[b][t] = BigInt(bv == 1 ? -1 : 0);
        else if (base_var > 0) a[b][t] = BigInt(bv == base_var ? 1 : 0);
        b++;
    }
    if (t != b || t == 0) return false;
    BigInt prev(1);
    for (int c = 0; c < t; c++) {
        int pr = c;
        while (pr < t && a[pr][c].is_zero()) pr++;
        if (pr == t) return false;
        if (pr != c) swap(a[pr], a[c]);
        BigInt piv = a[c][c];
        for (int j = 0; j < t; j++) if (j != c) {
            for (int h = 0; h <= t; h++) if (h != c)
                a[j][h] = (a[j][h] * piv - a[j][c] * a[c][h]) / prev;
            a[j][c] = BigInt(0);
        }
        prev = piv;
    }
    BigInt denom = prev.sign < 0 ? -prev : prev;
    BigInt g = (base_sr > 0) ? denom : BigInt(0);
    for (int h = 0; h < t; h++) if (row_map[id[h]] > 0) g = BigInt::gcd(g, a[h][t]);
    if (g.is_zero()) return false;
    vector<pair<int, Z>> ray;
    if (base_sr > 0) {
        Z zv = 0;
        if (!(denom / g).fits_z(zv)) return false;
        if (zv > 0) ray.emplace_back(base_sr, zv);
    }
    for (int h = 0; h < t; h++) {
        int sr = row_map[id[h]];
        if (sr == 0) continue;
        BigInt v = (prev.sign < 0 ? -a[h][t] : a[h][t]) / g;
        if (v.sign < 0) { neg_row_out = sr; return false; }
        Z zv = 0;
        if (!v.fits_z(zv)) return false;
        if (zv > 0) ray.emplace_back(sr, zv);
    }
    return finish_combos(nv, move(ray), out);
}

static constexpr int MAXDEP = 180;
vector<LP> P_stack;
LP scratch_lp;
LP clean_lp;
LP z_lp_buf;

// Fast extract from hybrid LP (2 dummy rows at slots 1, 2; real row k at slot k + 2)
bool try_fast_hybrid_leaf(const LP& l, int st, vector<pair<int, Z>>& out) {
    vector<pair<int, double>> dual;
    if (st == 0) {
        for (int j = 1; j <= l.nv; j++) {
            int nid = l.N[j] - W;
            if (nid >= 3 && l.r[0][j] > 1e-12) dual.emplace_back(nid - 2, l.r[0][j]);
        }
        return rationalize_dual(l.nv, dual, out);
    }
    if (st == -2) {
        int i = l.infeas_row;
        if (l.B[i] > W + 2) dual.emplace_back(l.B[i] - W - 2, 1.0);
        for (int k = 1; k <= l.nv; k++) {
            int nid = l.N[k] - W;
            if (nid >= 3 && l.r[i][k] > 1e-12) dual.emplace_back(nid - 2, l.r[i][k]);
        }
        return rationalize_dual(l.nv, dual, out);
    }
    return false;
}

// Bulletproof exact z-only LP check (maximize z = 1/K with delta=0!)
// Returns true if exact Farkas certificate built in out; else sets z_feasible=true if z > 0 exists!
bool solve_exact_z_leaf(int m, vector<pair<int, Z>>& out, bool& z_feasible, LP& out_z_lp) {
    z_feasible = false;
    int nv = G0 + m * (S + 1);
    vector<uint8_t> dropped(num_source + 1, 0);
    int last_dropped = -1;
    for (int attempt = 0; attempt < 40; attempt++) {
        clean_lp.init(G0, 1.0, 0.0); // 1 dummy row at slot 1 (x_1 <= 1.0)
        for (int k = 0; k < m; k++) clean_lp.expand();
        vector<int> order;
        for (int j = 1; j <= num_source; j++) if (!dropped[j]) order.push_back(j);
        if (attempt >= 12) {
            uint64_t rng = 0x9e3779b97f4a7c15ULL * (uint64_t)(attempt + 1);
            for (int idx = (int)order.size() - 1; idx > 0; idx--) {
                rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
                int sw = (int)((rng * 2685821657736338717ULL) % (uint64_t)(idx + 1));
                swap(order[idx], order[sw]);
            }
        }
        vector<int> row_map(2, 0); // row_map[1] = 0 (dummy)
        for (int j : order) {
            clean_lp.add(source_rows[j], false);
            row_map.push_back(j);
        }
        int st = clean_lp.solve_status(15000);
        if (st == -1) {
            for (int pseed = 1; pseed <= 10 && st == -1; pseed++) {
                clean_lp.init(G0, 1.0, 0.0);
                for (int k = 0; k < m; k++) clean_lp.expand();
                for (int j : order) clean_lp.add(source_rows[j], false);
                st = clean_lp.solve_perturbed(pseed + attempt * 17, 35000);
            }
        }
        if (st == 1) {
            if (attempt == 0) {
                z_feasible = true;
                out_z_lp.copy_from(clean_lp);
                return false;
            }
            // Undo bad drop and retry shuffled!
            if (last_dropped > 0) { dropped[last_dropped] = 0; last_dropped = -1; continue; }
            return false;
        }
        if (st == -2) {
            int neg_row = -1;
            if (bareiss_primal_ray(clean_lp, nv, row_map, out, neg_row)) return true;
            if (neg_row >= 1 && neg_row <= num_source && !dropped[neg_row]) {
                dropped[neg_row] = 1; last_dropped = neg_row; continue;
            }
            int dz = -1;
            for (int j = 1; j <= clean_lp.nv; j++) {
                if (clean_lp.N[j] > W && clean_lp.r[clean_lp.infeas_row][j] <= 1e-11) {
                    int sr = row_map[clean_lp.N[j] - W];
                    if (sr > 0 && !dropped[sr]) { dz = sr; break; }
                }
            }
            if (dz > 0) { dropped[dz] = 1; last_dropped = dz; continue; }
            last_dropped = -1;
            continue;
        }
        if (st == 0) {
            vector<pair<int, double>> dual;
            for (int j = 1; j <= clean_lp.nv; j++) {
                if (clean_lp.N[j] > W && clean_lp.r[0][j] > 1e-12) {
                    int sr = row_map[clean_lp.N[j] - W];
                    if (sr > 0) dual.emplace_back(sr, clean_lp.r[0][j]);
                }
            }
            if (rationalize_dual(nv, dual, out)) return true;
            int neg_row = -1;
            if (bareiss_z_dual(clean_lp, nv, row_map, out, neg_row)) return true;
            if (neg_row >= 1 && neg_row <= num_source && !dropped[neg_row]) {
                dropped[neg_row] = 1; last_dropped = neg_row; continue;
            }
            int dz = -1;
            for (int j = 1; j <= clean_lp.nv; j++) {
                if (clean_lp.N[j] > W && clean_lp.r[0][j] <= 1e-11) {
                    int sr = row_map[clean_lp.N[j] - W];
                    if (sr > 0 && !dropped[sr]) { dz = sr; break; }
                }
            }
            if (dz > 0) { dropped[dz] = 1; last_dropped = dz; continue; }
            if (attempt == 0 && clean_lp.r[0][0] > 1e-13) {
                z_feasible = true; out_z_lp.copy_from(clean_lp); return false;
            }
            last_dropped = -1;
            continue;
        }
    }
    return false;
}

long long visited_nodes = 0, backjumps = 0, lookahead_lps = 0, max_depth = 0, max_m_seen = 0, i_splits = 0;
vector<string> trail;

void append_fresh_rows(LP& z, int m, bool u0_ge1, bool record) {
    z.expand();
    {
        SRow r; r[1] = 4; r[VNVAR(m)] = -1;
        if (record) push_row(z, r); else z.add(r, true);
    }
    for (int t = 0; t < S; t++) {
        {
            SRow cap; if (u0_ge1) cap[1] = 4; cap[VX(m, t)] = 1; cap[VNVAR(m)] = -1;
            if (record) push_row(z, cap); else z.add(cap, true);
        }
        {
            SRow tot; tot[2] = -4;
            for (int l = 0; l <= m; l++) tot[VX(l, t)] = 1;
            if (record) push_row(z, tot); else z.add(tot, true);
        }
    }
}

void build_M_child(const LP& parent, LP& z, int m, const Facet& fm, int i,
                   const array<int, MAXM_CAP>& act_in, array<int, MAXM_CAP>& act_out,
                   bool u0_ge1, bool record) {
    z.copy_from(parent);
    act_out = act_in;
    if (i == m) {
        append_fresh_rows(z, m, u0_ge1, record);
        act_out[m] = 0;
    }
    for (int j = 0; j < i; j++) {
        SRow e; e[1] = 4 * (1 - fm.g); e[VNVAR(j)] = -fm.D;
        for (int t = 0; t < S; t++) e[VX(j, t)] = fm.c[t];
        if (record) push_row(z, e); else z.add(e, true);
    }
    {
        SRow r; r[1] = 4 * fm.g; r[VNVAR(i)] = fm.D;
        for (int t = 0; t < S; t++) r[VX(i, t)] = -fm.c[t];
        if (record) push_row(z, r); else z.add(r, true);
    }
    int fpm = forced_pos_mask(fm, u0_ge1);
    int newly = fpm & ~act_out[i];
    for (int t = 0; t < S; t++) if ((newly >> t) & 1) {
        { SRow pos; pos[1] = 4; pos[VX(i, t)] = -1; if (record) push_row(z, pos); else z.add(pos, true); }
        { SRow cov; cov[VX(i, t)] = 1; cov[3 + t] = 1; cov[VNVAR(i)] = -1; if (record) push_row(z, cov); else z.add(cov, true); }
        act_out[i] |= (1 << t);
    }
}

void build_G_zero_child(const LP& parent, LP& z, int ci, int mask, int h,
                        const array<int, MAXM_CAP>& act_in, const array<int, MAXM_CAP>& zro_in,
                        array<int, MAXM_CAP>& act_out, array<int, MAXM_CAP>& zro_out,
                        bool record) {
    z.copy_from(parent);
    act_out = act_in;
    zro_out = zro_in;
    int unk = mask & ~act_in[ci];
    for (int j = 0; j < h; j++) if ((unk >> j) & 1) {
        { SRow pos; pos[1] = 4; pos[VX(ci, j)] = -1; if (record) push_row(z, pos); else z.add(pos, true); }
        { SRow cov; cov[VX(ci, j)] = 1; cov[3 + j] = 1; cov[VNVAR(ci)] = -1; if (record) push_row(z, cov); else z.add(cov, true); }
        act_out[ci] |= (1 << j);
    }
    {
        SRow zr; zr[VX(ci, h)] = 1;
        if (record) push_row(z, zr); else z.add(zr, true);
        zro_out[ci] |= (1 << h);
    }
}

void build_G_active_child(const LP& parent, LP& z, int ci, int mask, int h,
                          const array<int, MAXM_CAP>& act_in, array<int, MAXM_CAP>& act_out,
                          bool record) {
    z.copy_from(parent);
    act_out = act_in;
    int sz = std::popcount((unsigned)mask);
    int unk = mask & ~act_in[ci];
    for (int j = 0; j < S; j++) if (((mask >> j) & 1) && j != h) {
        SRow e; e[VX(ci, h)] = 1; e[VX(ci, j)] = -1;
        if (j < h) e[1] = 4;
        if (record) push_row(z, e); else z.add(e, true);
    }
    if (!((act_in[ci] >> h) & 1)) {
        SRow pos; pos[1] = 4; pos[VX(ci, h)] = -1;
        if (record) push_row(z, pos); else z.add(pos, true);
    }
    if (sz >= 2) {
        for (int j = 0; j < S; j++) if ((unk >> j) & 1) {
            SRow cov; cov[VX(ci, j)] = 1; cov[3 + j] = 1; cov[VNVAR(ci)] = -1;
            if (record) push_row(z, cov); else z.add(cov, true);
        }
    }
    act_out[ci] |= mask;

    SRow pr; pr[VX(ci, h)] = 1; pr[VNVAR(ci)] = -1;
    int full_mask = (1 << S) - 1;
    if (sz == 1) {
        pr[3 + h] = 1;
    } else if (sz == 2 && S == 4) {
        int u = std::countr_zero((unsigned)mask);
        int v = 31 - std::countl_zero((unsigned)mask);
        pr[pairvar[u][v]] = 1;
    } else if (sz == S - 1) {
        int o = std::countr_zero((unsigned)(full_mask ^ mask));
        pr[1] = 1; pr[2] = 3; pr[3 + o] = -1; pr.cov = 1;
    } else {
        assert(sz == S);
        pr[1] = 5; pr[2] = 3; pr.cov = 1;
    }
    if (record) push_row(z, pr); else z.add(pr, true);
}

SolveRes make_leaf_res(vector<pair<int, Z>> combos) {
    SolveRes res;
    res.node = make_unique<ProofNode>();
    res.node->kind = 'L';
    for (auto& [idx, w] : combos) set_row_bit(res.used_rows, idx);
    res.node->leaf_combos = move(combos);
    return res;
}

SolveRes solve_tree(int m, int dep, array<int, MAXM_CAP> act, array<int, MAXM_CAP> zro,
                    bool u0_ge1, vector<uint8_t>& blocked_facets) {
    LP& l = P_stack[dep];
    visited_nodes++;
    if (dep > max_depth) max_depth = dep;
    if (m > max_m_seen) max_m_seen = m;

    if (visited_nodes % 25000 == 0) {
        cerr << "[sharp progress] visited=" << visited_nodes << " backjumps=" << backjumps
             << " I=" << i_splits << " max_dep=" << max_depth << " max_m=" << max_m_seen
             << " lps=" << lookahead_lps << " t=" << fixed << setprecision(2) << clock() / 1e6 << "s\n";
    }
    if (visited_nodes > STOP_NODES) {
        cerr << "STOP_NODES reached (" << STOP_NODES << ")\n";
        exit(4);
    }

    int st = l.solve_status();
    if (st <= 0) {
        vector<pair<int, Z>> combos;
        if (try_fast_hybrid_leaf(l, st, combos)) return make_leaf_res(move(combos));
        bool z_feas = false;
        if (solve_exact_z_leaf(m, combos, z_feas, z_lp_buf)) return make_leaf_res(move(combos));
        if (z_feas) {
            goto branch_with_zlp;
        }
        cerr << "FAIL leaf at visited=" << visited_nodes << " dep=" << dep << " m=" << m << "\n";
        exit(5);
    }
    if (l.val(1) < 1e-9) {
        vector<pair<int, Z>> combos;
        bool z_feas = false;
        if (solve_exact_z_leaf(m, combos, z_feas, z_lp_buf)) return make_leaf_res(move(combos));
    }

branch_with_zlp:;
    if (OPT_ROOT_U0 && dep == 0 && !u0_ge1) {
        i_splits++;
        SolveRes out;
        out.node = make_unique<ProofNode>();
        out.node->kind = (char)73;
        out.node->ivar = 3;
        out.node->icut = 0;
        int saved_src = num_source;
        for (int dir = 0; dir < 2; dir++) {
            SRow r;
            if (dir == 0) { r[3] = 1; r[1] = 0; }
            else { r[3] = -1; r[1] = 4; }
            P_stack[dep + 1].copy_from(l);
            push_row(P_stack[dep + 1], r);
            trail.push_back(dir ? "I3.0+" : "I3.0-");
            SolveRes cr = solve_tree(m, dep + 1, act, zro, dir == 1, blocked_facets);
            trail.pop_back();
            num_source = saved_src;
            merge_res(out, cr);
            out.node->children.push_back(move(cr.node));
        }
        return out;
    }
    int hdep = dep - (OPT_ROOT_U0 ? 1 : 0);
    if (OPT_FORCE_HEAVY && hdep >= 0 && hdep < S) {
        string target = "h" + to_string(S - 1 - hdep);
        int mi = -1;
        for (int k = 0; k < (int)menu.size(); k++) if (menu[k].name == target) { mi = k; break; }
        assert(mi >= 0);
        const Menu& ch = menu[mi];
        SolveRes out;
        out.node = make_unique<ProofNode>();
        out.node->kind = 'M';
        out.node->menu_idx = mi;
        int saved_src = num_source;
        for (size_t fp = 0; fp < ch.facets.size(); fp++) {
            const Facet& fm = ch.facets[fp];
            int fid = ch.facet_ids[fp];
            uint8_t prev_blk = blocked_facets[fid];
            blocked_facets[fid] = 1;
            for (int i = 0; i <= m; i++) {
                if ((int)OPT_ONLY_HEAVY.size() == S && i != OPT_ONLY_HEAVY[hdep]) continue;
                assert(i < MAXM && dep + 1 < MAXDEP);
                array<int, MAXM_CAP> act2;
                build_M_child(l, P_stack[dep + 1], m, fm, i, act, act2, u0_ge1, true);
                array<int, MAXM_CAP> zro2 = zro;
                if (i == m) zro2[m] = 0;
                trail.push_back(ch.name + "." + to_string(i));
                SolveRes cr = solve_tree(m + (i == m), dep + 1, act2, zro2, u0_ge1, blocked_facets);
                trail.pop_back();
                merge_res(out, cr);
                out.node->children.push_back(move(cr.node));
                num_source = saved_src;
            }
            blocked_facets[fid] = prev_blk;
        }
        return out;
    }

    // Current witness values (scaled by 1/K, so z = 1/K, u_t/K = V_{3+t}/4, etc.)
    double z_val = l.val(1);
    double d_val = l.val(2);
    double parent_gap = max(1e-6, d_val + OPT_Z_WEIGHT * z_val);
    double uval[MAXS] = {};
    for (int t = 0; t < S; t++) uval[t] = l.val(3 + t);
    double xval[MAXM_CAP][MAXS + 1] = {};
    for (int i = 0; i < m; i++)
        for (int t = 0; t <= S; t++) xval[i][t] = l.val(VX(i, t));

    // 1. Violated G candidates
    struct GCand {
        int ci, mask, n_total, n_feas;
        double viol, sum_gap;
    };
    vector<GCand> gcands;
    int full_mask = (1 << S) - 1;
    for (int i = 0; i < m; i++) {
        for (int mask = 1; mask <= full_mask; mask++) {
            if (mask & zro[i]) continue;
            int sz = std::popcount((unsigned)mask);
            if (sz == 1 && (mask & act[i])) continue;
            double lo = 1e9;
            for (int t = 0; t < S; t++) if ((mask >> t) & 1) lo = min(lo, xval[i][t]);
            if (lo < EPS) {
                // Allow singleton G on phantom n_i/K = 0 classes (can arise at z = 0 on g = -1 facets)
                if (!(sz == 1 && xval[i][S] < EPS)) continue;
            }
            double req = 0.0;
            if (sz == 1) {
                req = uval[std::countr_zero((unsigned)mask)];
            } else if (sz == 2 && S == 4) {
                int u = std::countr_zero((unsigned)mask);
                int v = 31 - std::countl_zero((unsigned)mask);
                req = l.val(pairvar[u][v]);
            } else if (sz == S - 1) {
                int o = std::countr_zero((unsigned)(full_mask ^ mask));
                req = 3.0 + d_val + z_val - uval[o];
            } else {
                req = 3.0 + d_val + 5.0 * z_val;
            }
            double viol = lo + req - xval[i][S];
            if (viol <= EPS && !(sz == 1 && xval[i][S] < EPS)) continue;
            int unk = mask & ~act[i];
            int ntot = std::popcount((unsigned)unk) + sz;
            gcands.push_back({i, mask, ntot, -1, viol, 0.0});
        }
    }
    sort(gcands.begin(), gcands.end(), [](const GCand& a, const GCand& b) {
        if (a.n_total != b.n_total) return a.n_total < b.n_total;
        return a.viol > b.viol;
    });

    int best_g_idx = -1;
    double best_g_score = 1e30;
    int best_g_feas = 1e9, best_g_tot = 1e9;
    int g_probe_limit = min((int)gcands.size(), OPT_G_LIMIT);
    for (int gi = 0; gi < g_probe_limit; gi++) {
        auto& gc = gcands[gi];
        int nfeas = 0;
        double sgap = 0.0;
        int unk = gc.mask & ~act[gc.ci];
        array<int, MAXM_CAP> act2, zro2;
        for (int h = 0; h < S; h++) if ((unk >> h) & 1) {
            build_G_zero_child(l, scratch_lp, gc.ci, gc.mask, h, act, zro, act2, zro2, false);
            lookahead_lps++;
            int s0 = scratch_lp.solve_status();
            if (s0 == 1) { nfeas++; sgap += pow(max(0.0, scratch_lp.r[0][0] / parent_gap), OPT_GAP_EXP); }
            else if (s0 == -1) { nfeas++; sgap += 1.0; }
        }
        for (int h = 0; h < S; h++) if ((gc.mask >> h) & 1) {
            build_G_active_child(l, scratch_lp, gc.ci, gc.mask, h, act, act2, false);
            lookahead_lps++;
            int s0 = scratch_lp.solve_status();
            if (s0 == 1) { nfeas++; sgap += pow(max(0.0, scratch_lp.r[0][0] / parent_gap), OPT_GAP_EXP); }
            else if (s0 == -1) { nfeas++; sgap += 1.0; }
        }
        gc.n_feas = nfeas;
        gc.sum_gap = sgap;
        double sc = nfeas + OPT_GAP_WEIGHT * sgap + OPT_TOT_WEIGHT * gc.n_total + OPT_G_PENALTY;
        if (sc < best_g_score - 1e-12) {
            best_g_score = sc;
            best_g_feas = nfeas;
            best_g_tot = gc.n_total;
            best_g_idx = gi;
        }
        if (best_g_feas == 0 && best_g_tot <= 2) break;
    }

    auto exec_G = [&](const GCand& gc) -> SolveRes {
        SolveRes out;
        out.node = make_unique<ProofNode>();
        out.node->kind = 'G';
        out.node->ci = gc.ci;
        out.node->mask = gc.mask;
        out.touched_act[gc.ci] |= gc.mask;
        int saved_src = num_source;
        int unk = gc.mask & ~act[gc.ci];
        for (int h = 0; h < S; h++) if ((unk >> h) & 1) {
            assert(dep + 1 < MAXDEP);
            array<int, MAXM_CAP> act2, zro2;
            build_G_zero_child(l, P_stack[dep + 1], gc.ci, gc.mask, h, act, zro, act2, zro2, true);
            int child_src = num_source;
            int added_act = act2[gc.ci] ^ act[gc.ci];
            trail.push_back("G" + to_string(gc.ci) + "." + to_string(gc.mask) + ".z" + to_string(h));
            SolveRes cr = solve_tree(m, dep + 1, act2, zro2, u0_ge1, blocked_facets);
            trail.pop_back();
            num_source = saved_src;
            if (OPT_BACKJUMP && !any_row_in_range(cr.used_rows, saved_src + 1, child_src) &&
                (cr.touched_act[gc.ci] & added_act) == 0) {
                int delta = child_src - saved_src;
                shift_rows_in_tree(cr.node.get(), saved_src, delta);
                shift_used_bits(cr.used_rows, saved_src, delta);
                backjumps++;
                return cr;
            }
            merge_res(out, cr);
            out.node->children.push_back(move(cr.node));
        }
        for (int h = 0; h < S; h++) if ((gc.mask >> h) & 1) {
            assert(dep + 1 < MAXDEP);
            array<int, MAXM_CAP> act2;
            build_G_active_child(l, P_stack[dep + 1], gc.ci, gc.mask, h, act, act2, true);
            int child_src = num_source;
            int added_act = act2[gc.ci] ^ act[gc.ci];
            trail.push_back("G" + to_string(gc.ci) + "." + to_string(gc.mask) + ".a" + to_string(h));
            SolveRes cr = solve_tree(m, dep + 1, act2, zro, u0_ge1, blocked_facets);
            trail.pop_back();
            num_source = saved_src;
            if (OPT_BACKJUMP && !any_row_in_range(cr.used_rows, saved_src + 1, child_src) &&
                (cr.touched_act[gc.ci] & added_act) == 0) {
                int delta = child_src - saved_src;
                shift_rows_in_tree(cr.node.get(), saved_src, delta);
                shift_used_bits(cr.used_rows, saved_src, delta);
                backjumps++;
                return cr;
            }
            merge_res(out, cr);
            out.node->children.push_back(move(cr.node));
        }
        return out;
    };

    if (best_g_idx >= 0 && best_g_feas == 0 && best_g_tot <= m + 1) {
        return exec_G(gcands[best_g_idx]);
    }

    // 2. Collect M candidates
    int nF = (int)unique_facets.size();
    vector<int> mcands;
    for (int mi = 0; mi < (int)menu.size(); mi++) {
        if (OPT_FORCE_HEAVY && menu[mi].name[0] == 'h') continue;
        if (OPT_NO_D && menu[mi].name[0] == 'd') continue;
        bool ok = true;
        for (int fi : menu[mi].facet_ids) if (blocked_facets[fi]) { ok = false; break; }
        if (!ok) continue;
        if (!OPT_UNFILTERED_M) {
            for (int fi : menu[mi].facet_ids) {
                const Facet& fm = unique_facets[fi];
                for (int i = 0; i < m; i++) {
                    // Valid: c*x - D*n + 4*(1 - g)*z <= 0
                    double lhs = 4.0 * (1 - fm.g) * z_val - fm.D * xval[i][S];
                    for (int t = 0; t < S; t++) lhs += fm.c[t] * xval[i][t];
                    if (lhs > EPS) { ok = false; break; }
                }
                if (!ok) break;
            }
        }
        if (ok) mcands.push_back(mi);
    }

    int best_m_idx = -1;
    double best_m_score = 1e30;
    int best_m_feas = 1e9, best_m_tot = 1e9;

    if (!mcands.empty() && m < MAXM) {
        int stride = m + 1;
        vector<int8_t> fstat(nF * stride, 0);
        vector<double> fgap(nF * stride, 0.0);

        auto record_witness = [&](const LP& wlp, int wm) {
            double wz = wlp.val(1);
            double wg = max(0.0, wlp.r[0][0]);
            double wx[MAXM_CAP][MAXS + 1];
            for (int i = 0; i < wm; i++)
                for (int t = 0; t <= S; t++) wx[i][t] = wlp.val(VX(i, t));
            for (int fi = 0; fi < nF; fi++) {
                if (blocked_facets[fi]) continue;
                const Facet& fm = unique_facets[fi];
                int fpm = forced_pos_mask(fm, u0_ge1);
                bool earlier_ok = true;
                for (int i = 0; i < wm && earlier_ok; i++) {
                    // Failure: 4*g*z + D*n - c*x <= 0  <=>  c*x - D*n >= 4*g*z
                    double fail_slack = fm.D * wx[i][S] + 4.0 * fm.g * wz;
                    for (int t = 0; t < S; t++) fail_slack -= fm.c[t] * wx[i][t];
                    if (fail_slack <= EPS) {
                        bool fpok = true;
                        for (int t = 0; t < S; t++) if ((fpm >> t) & 1) {
                            if (wx[i][t] < 4.0 * wz - EPS || wx[i][t] + wlp.val(3 + t) > wx[i][S] + EPS) {
                                fpok = false; break;
                            }
                        }
                        if (fpok) {
                            int key = fi * stride + i;
                            if (fstat[key] == 0) fstat[key] = 1;
                            if (fstat[key] == 1 && wg > fgap[key]) fgap[key] = wg;
                        }
                    }
                    double succ_lhs = 4.0 * (1 - fm.g) * wz - fm.D * wx[i][S];
                    for (int t = 0; t < S; t++) succ_lhs += fm.c[t] * wx[i][t];
                    if (succ_lhs > EPS) earlier_ok = false;
                }
            }
        };

        record_witness(l, m);

        int probes = 0;
        while (probes < OPT_LOOKAHEAD_CAP) {
            int pick = -1;
            double best_sc = 1e30;
            bool pick_exact = false;
            int pick_feas = 0, pick_tot = 0;

            for (int mi : mcands) {
                const auto& me = menu[mi];
                int nf = 0, nu = 0, nfresh = 0, ninexact = 0;
                double sgap = 0.0;
                int tot = (int)me.facet_ids.size() * stride;
                for (int fi : me.facet_ids) {
                    for (int i = 0; i < stride; i++) {
                        int key = fi * stride + i;
                        int8_t sf = fstat[key];
                        if (sf == 1 || sf == 3) {
                            nf++;
                            if (i == m) nfresh++;
                            sgap += pow(fgap[key] / parent_gap, OPT_GAP_EXP);
                            if (sf == 1) ninexact++;
                        } else if (sf == 0) {
                            nu++;
                        }
                    }
                }
                double sc = nf + OPT_GAP_WEIGHT * sgap + 0.15 * nfresh + OPT_TOT_WEIGHT * tot + 0.001 * nu;
                if (sc < best_sc - 1e-12) {
                    best_sc = sc;
                    pick = mi;
                    pick_exact = (nu == 0 && ninexact == 0);
                    pick_feas = nf;
                    pick_tot = tot;
                }
            }
            if (pick < 0) break;
            if (pick_exact) {
                best_m_idx = pick;
                best_m_score = best_sc;
                best_m_feas = pick_feas;
                best_m_tot = pick_tot;
                break;
            }
            int p_fi = -1, p_i = -1;
            for (int fi : menu[pick].facet_ids) if (fstat[fi * stride + m] == 0) { p_fi = fi; p_i = m; break; }
            if (p_fi < 0) {
                for (int fi : menu[pick].facet_ids) {
                    for (int i = 0; i < m; i++) if (fstat[fi * stride + i] == 0) { p_fi = fi; p_i = i; break; }
                    if (p_fi >= 0) break;
                }
            }
            if (p_fi < 0) {
                for (int fi : menu[pick].facet_ids) {
                    for (int i = 0; i < stride; i++) if (fstat[fi * stride + i] == 1) { p_fi = fi; p_i = i; break; }
                    if (p_fi >= 0) break;
                }
            }
            assert(p_fi >= 0);
            array<int, MAXM_CAP> act2;
            build_M_child(l, scratch_lp, m, unique_facets[p_fi], p_i, act, act2, u0_ge1, false);
            lookahead_lps++;
            probes++;
            int stp = scratch_lp.solve_status();
            int key = p_fi * stride + p_i;
            if (stp == 0 || stp == -2) {
                fstat[key] = 2; fgap[key] = 0.0;
            } else {
                fstat[key] = 3;
                fgap[key] = (stp == 1 ? max(0.0, scratch_lp.r[0][0]) : parent_gap);
                if (stp == 1) record_witness(scratch_lp, m + (p_i == m));
            }
        }
        if (best_m_idx < 0) {
            double best_sc = 1e30;
            for (int mi : mcands) {
                const auto& me = menu[mi];
                int nf = 0, nu = 0, nfresh = 0;
                double sgap = 0.0;
                int tot = (int)me.facet_ids.size() * stride;
                for (int fi : me.facet_ids) {
                    for (int i = 0; i < stride; i++) {
                        int key = fi * stride + i;
                        int8_t sf = fstat[key];
                        if (sf == 1 || sf == 3) { nf++; if (i == m) nfresh++; sgap += pow(fgap[key] / parent_gap, OPT_GAP_EXP); }
                        else if (sf == 0) { nu++; if (i == m) nfresh++; sgap += 1.0; }
                    }
                }
                double sc = (nf + nu) + OPT_GAP_WEIGHT * sgap + 0.15 * nfresh + OPT_TOT_WEIGHT * tot;
                if (sc < best_sc) {
                    best_sc = sc; best_m_idx = mi; best_m_score = sc;
                    best_m_feas = nf + nu; best_m_tot = tot;
                }
            }
        }
    }

    // 2.5 Optional early I strong-branching on u_t = 0 vs u_t >= 1 (only 2 children!)
    int best_i_vid = -1, best_i_cut = 0, best_i_feas = 1e9;
    double best_i_score = 1e30;
    if (OPT_EARLY_I && z_val > 1e-6) {
        for (int t = 0; t < S; t++) {
            double uv = uval[t] / (4.0 * z_val);
            if (uv > 1e-3 && uv < 0.999) {
                int vid = 3 + t, cut = 0;
                int nfeas = 0;
                double sgap = 0.0;
                for (int dir = 0; dir < 2; dir++) {
                    SRow r;
                    if (dir == 0) { r[vid] = 1; r[1] = 0; }
                    else { r[vid] = -1; r[1] = 4; }
                    scratch_lp.copy_from(l);
                    scratch_lp.add(r, true);
                    lookahead_lps++;
                    int s0 = scratch_lp.solve_status();
                    if (s0 == 1) { nfeas++; sgap += pow(max(0.0, scratch_lp.r[0][0] / parent_gap), OPT_GAP_EXP); }
                    else if (s0 == -1) { nfeas++; sgap += 1.0; }
                }
                double sc = nfeas + OPT_GAP_WEIGHT * sgap + OPT_TOT_WEIGHT * 2.0;
                if (sc < best_i_score - 1e-12) {
                    best_i_score = sc; best_i_feas = nfeas; best_i_vid = vid; best_i_cut = cut;
                }
            }
        }
    }

    // 3. Choose between best G, best M, and (optional) best I
    int pick_kind = 0; // 1=G, 2=M, 3=I
    double pick_sc = 1e30;
    if (best_g_idx >= 0) { pick_kind = 1; pick_sc = best_g_score; }
    if (best_m_idx >= 0) {
        bool m_wins = (pick_kind == 0);
        if (!m_wins) {
            if (best_g_feas == 0 && best_m_feas == 0) m_wins = (best_m_tot < best_g_tot);
            else if (best_m_feas == 0) m_wins = true;
            else if (best_g_feas == 0) m_wins = false;
            else m_wins = OPT_M_FIRST ? true : (best_m_score < best_g_score);
        }
        if (m_wins) { pick_kind = 2; pick_sc = best_m_score; }
    }
    if (best_i_vid >= 2) {
        int cur_feas = (pick_kind == 1) ? best_g_feas : (pick_kind == 2 ? best_m_feas : 999);
        bool i_wins = (pick_kind == 0) || (best_i_feas == 0 && cur_feas > 0) ||
                      (best_i_feas == 0 && cur_feas == 0 && 2 < ((pick_kind == 1) ? best_g_tot : best_m_tot)) ||
                      (cur_feas > 0 && best_i_score < pick_sc);
        if (i_wins) pick_kind = 3;
    }

    if (pick_kind == 3) {
        i_splits++;
        SolveRes out;
        out.node = make_unique<ProofNode>();
        out.node->kind = 'I';
        out.node->ivar = best_i_vid;
        out.node->icut = best_i_cut;
        int sc = (best_i_vid == 2) ? 1 : 4;
        int saved_src = num_source;
        for (int dir = 0; dir < 2; dir++) {
            SRow r;
            if (dir == 0) { r[best_i_vid] = 1; r[1] = -sc * best_i_cut; }
            else { r[best_i_vid] = -1; r[1] = sc * (best_i_cut + 1); }
            P_stack[dep + 1].copy_from(l);
            push_row(P_stack[dep + 1], r);
            bool u2 = u0_ge1 || (dir == 1 && best_i_vid == 3);
            if (!u0_ge1 && u2) { for (int ci = 0; ci < m; ci++) for (int t = 0; t < S; t++) { SRow c1; c1[1] = 4; c1[VX(ci, t)] = 1; c1[VNVAR(ci)] = -1; push_row(P_stack[dep + 1], c1); } }
            int child_src = num_source;
            trail.push_back("I" + to_string(best_i_vid) + "." + to_string(best_i_cut) + (dir ? "+" : "-"));
            SolveRes cr = solve_tree(m, dep + 1, act, zro, u2, blocked_facets);
            trail.pop_back();
            num_source = saved_src;
            if (OPT_BACKJUMP && !(!u0_ge1 && u2) && !any_row_in_range(cr.used_rows, saved_src + 1, child_src)) {
                int delta = child_src - saved_src;
                shift_rows_in_tree(cr.node.get(), saved_src, delta);
                shift_used_bits(cr.used_rows, saved_src, delta);
                backjumps++;
                return cr;
            }
            merge_res(out, cr);
            out.node->children.push_back(move(cr.node));
        }
        return out;
    }

    if (pick_kind == 1) return exec_G(gcands[best_g_idx]);

    if (pick_kind == 2) {
        const Menu& me = menu[best_m_idx];
        SolveRes out;
        out.node = make_unique<ProofNode>();
        out.node->kind = 'M';
        out.node->menu_idx = best_m_idx;
        int saved_src = num_source;
        for (size_t fp = 0; fp < me.facets.size(); fp++) {
            const Facet& fm = me.facets[fp];
            int fid = me.facet_ids[fp];
            int fpm = forced_pos_mask(fm, u0_ge1);
            uint8_t prev_blk = blocked_facets[fid];
            blocked_facets[fid] = 1;
            for (int i = 0; i <= m; i++) {
                assert(i < MAXM && dep + 1 < MAXDEP);
                array<int, MAXM_CAP> act2;
                build_M_child(l, P_stack[dep + 1], m, fm, i, act, act2, u0_ge1, true);
                int child_src = num_source;
                array<int, MAXM_CAP> zro2 = zro;
                if (i == m) zro2[m] = 0;
                int added_act = (i < m) ? (act2[i] ^ act[i]) : 0;
                if (i < m) out.touched_act[i] |= fpm;
                trail.push_back(me.name + "." + to_string(i));
                SolveRes cr = solve_tree(m + (i == m), dep + 1, act2, zro2, u0_ge1, blocked_facets);
                trail.pop_back();
                num_source = saved_src;

                if (OPT_BACKJUMP && i < m &&
                    !any_row_in_range(cr.used_rows, saved_src + 1, child_src) &&
                    (cr.touched_act[i] & added_act) == 0) {
                    int delta = child_src - saved_src;
                    shift_rows_in_tree(cr.node.get(), saved_src, delta);
                    shift_used_bits(cr.used_rows, saved_src, delta);
                    blocked_facets[fid] = prev_blk;
                    backjumps++;
                    return cr;
                }
                merge_res(out, cr);
                out.node->children.push_back(move(cr.node));
            }
            blocked_facets[fid] = prev_blk;
        }
        return out;
    }

    // 4. Fallback: exact integer split I <var_id> <cutoff> on fractional integer variable!
    // First check exact z-only LP (maybe z > 0 is actually infeasible even though delta > 0 at z=0!)
    {
        vector<pair<int, Z>> combos;
        bool z_feas = false;
        if (solve_exact_z_leaf(m, combos, z_feas, z_lp_buf)) return make_leaf_res(move(combos));
        if (z_feas) {
            double zz = z_lp_buf.val(1);
            int nvars = G0 + m * (S + 1);
            int best_vid = -1, best_cut = -1;
            double best_frac = 0.0;
            auto consider = [&](int vid, double val, double prio_bonus) {
                if (val < -1e-6 || val > 1000.0) return;
                int fl = (int)floor(val + 1e-9);
                double fr = val - fl;
                if (fr > 1e-4 && fr < 1.0 - 1e-4 && fl >= 0 && fl <= 1000) {
                    double score = min(fr, 1.0 - fr) + prio_bonus;
                    if (score > best_frac) { best_frac = score; best_vid = vid; best_cut = fl; }
                }
            };
            if (zz > 1e-7) {
                for (int t = 0; t < S; t++) consider(3 + t, z_lp_buf.val(3 + t) / (4.0 * zz), 2.0);
                if (S == 4) for (int vid = 7; vid <= 12; vid++) consider(vid, z_lp_buf.val(vid) / (4.0 * zz), 1.5);
                consider(2, 1.0 / zz, 1.0);
                for (int vid = G0 + 1; vid <= nvars; vid++) consider(vid, z_lp_buf.val(vid) / (4.0 * zz), 0.5);
            }
            if (best_vid >= 2) {
                i_splits++;
                SolveRes out;
                out.node = make_unique<ProofNode>();
                out.node->kind = 'I';
                out.node->ivar = best_vid;
                out.node->icut = best_cut;
                int sc = (best_vid == 2) ? 1 : 4;
                int saved_src = num_source;
                for (int dir = 0; dir < 2; dir++) {
                    SRow r;
                    if (dir == 0) { r[best_vid] = 1; r[1] = -sc * best_cut; }
                    else { r[best_vid] = -1; r[1] = sc * (best_cut + 1); }
                    P_stack[dep + 1].copy_from(l);
                    push_row(P_stack[dep + 1], r);
                    bool u2 = u0_ge1 || (dir == 1 && best_vid == 3);
                    if (!u0_ge1 && u2) { for (int ci = 0; ci < m; ci++) for (int t = 0; t < S; t++) { SRow c1; c1[1] = 4; c1[VX(ci, t)] = 1; c1[VNVAR(ci)] = -1; push_row(P_stack[dep + 1], c1); } }
                    int child_src = num_source;
                    trail.push_back("I" + to_string(best_vid) + "." + to_string(best_cut) + (dir ? "+" : "-"));
                    SolveRes cr = solve_tree(m, dep + 1, act, zro, u2, blocked_facets);
                    trail.pop_back();
                    num_source = saved_src;
                    if (OPT_BACKJUMP && !(!u0_ge1 && u2) && !any_row_in_range(cr.used_rows, saved_src + 1, child_src)) {
                        int delta = child_src - saved_src;
                        shift_rows_in_tree(cr.node.get(), saved_src, delta);
                        shift_used_bits(cr.used_rows, saved_src, delta);
                        backjumps++;
                        return cr;
                    }
                    merge_res(out, cr);
                    out.node->children.push_back(move(cr.node));
                }
                return out;
            }
        }
    }

    cerr << setprecision(15) << "ESCAPE S=" << S << " m=" << m << " z=" << z_val << " d=" << d_val
         << " nG=" << gcands.size() << " nM=" << mcands.size() << " visited=" << visited_nodes << "\n";
    cerr << "trail:";
    for (auto& s : trail) cerr << " " << s;
    cerr << "\n";
    exit(8);
}

long long final_nodes = 0, final_leaves = 0, final_G = 0, final_M = 0, final_I = 0;
map<char, long long> final_by_menu;

void emit_tree(const ProofNode* nd, ostream* os) {
    final_nodes++;
    if (nd->kind == 'L') {
        final_leaves++;
        if (os) {
            (*os) << "L";
            for (auto [idx, w] : nd->leaf_combos) (*os) << " " << idx << " " << w;
            (*os) << "\n";
        }
    } else if (nd->kind == 'G') {
        final_G++;
        if (os) (*os) << "G " << nd->ci << " " << nd->mask << "\n";
        for (auto& ch : nd->children) emit_tree(ch.get(), os);
    } else if (nd->kind == 'M') {
        final_M++;
        final_by_menu[menu[nd->menu_idx].name[0]]++;
        if (os) (*os) << "M " << menu[nd->menu_idx].name << "\n";
        for (auto& ch : nd->children) emit_tree(ch.get(), os);
    } else if (nd->kind == 'I') {
        final_I++;
        if (os) (*os) << "I " << nd->ivar << " " << nd->icut << "\n";
        for (auto& ch : nd->children) emit_tree(ch.get(), os);
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--s" && i + 1 < argc) S = stoi(argv[++i]);
        else if (a == "--max-m" && i + 1 < argc) MAXM = stoi(argv[++i]);
        else if (a == "--max-nodes" && i + 1 < argc) STOP_NODES = stoll(argv[++i]);
        else if (a == "--lookahead" && i + 1 < argc) OPT_LOOKAHEAD_CAP = stoi(argv[++i]);
        else if (a == "--gap-weight" && i + 1 < argc) OPT_GAP_WEIGHT = stod(argv[++i]);
        else if (a == "--gap-exp" && i + 1 < argc) OPT_GAP_EXP = stod(argv[++i]);
        else if (a == "--z-weight" && i + 1 < argc) OPT_Z_WEIGHT = stod(argv[++i]);
        else if (a == "--g-limit" && i + 1 < argc) OPT_G_LIMIT = stoi(argv[++i]);
        else if (a == "--tot-weight" && i + 1 < argc) OPT_TOT_WEIGHT = stod(argv[++i]);
        else if (a == "--g-penalty" && i + 1 < argc) OPT_G_PENALTY = stod(argv[++i]);
        else if (a == "--m-first") OPT_M_FIRST = true;
        else if (a == "--no-d") OPT_NO_D = true;
        else if (a == "--no-force-heavy") OPT_FORCE_HEAVY = false;
        else if (a == "--no-backjump") OPT_BACKJUMP = false;
        else if (a == "--unfiltered-m") OPT_UNFILTERED_M = true;
        else if (a == "--inductive-b") OPT_INDUCTIVE_B = true;
        else if (a == "--early-i") OPT_EARLY_I = true;
        else if (a == "--root-u0") OPT_ROOT_U0 = true;
        else if (a == "--only-heavy" && i + 1 < argc) {
            string hs = argv[++i];
            OPT_ONLY_HEAVY.clear();
            for (char c : hs) if (c >= '0' && c <= '9') OPT_ONLY_HEAVY.push_back(c - '0');
        }
        else if (a == "--cert" && i + 1 < argc) CERT_OUT = argv[++i];
        else { cerr << "Unknown arg: " << a << "\n"; return 1; }
    }
    assert(S >= 2 && S <= MAXS);
    assert(MAXM <= MAXM_CAP);

    init_menu();
    P_stack.resize(MAXDEP);
    build_base(P_stack[0]);

    array<int, MAXM_CAP> act{}, zro{};
    vector<uint8_t> blocked_facets(unique_facets.size(), 0);
    SolveRes root = solve_tree(0, 0, act, zro, false, blocked_facets);

    ofstream fout;
    ostream* os = nullptr;
    if (!CERT_OUT.empty()) {
        fout.open(CERT_OUT);
        assert(fout.good());
        os = &fout;
        (*os) << "H S=" << S << " indB=" << (OPT_INDUCTIVE_B ? 1 : 0) << "\n";
    }
    emit_tree(root.node.get(), os);

    cerr << "SHARP_COMPLETE S=" << S
         << " nodes=" << final_nodes
         << " leaves=" << final_leaves
         << " G=" << final_G
         << " M=" << final_M
         << " I=" << final_I
         << " visited=" << visited_nodes
         << " backjumps=" << backjumps
         << " max_depth=" << max_depth
         << " max_m=" << max_m_seen
         << " lps=" << lookahead_lps
         << " time_s=" << fixed << setprecision(3) << clock() / 1e6 << "\n";
    cerr << "by_menu:";
    for (auto& [k, v] : final_by_menu) cerr << " " << k << "=" << v;
    cerr << "\n";
    return 0;
}
