#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Independent pure-stdlib Python exact-integer verifier for the sharp +2 complete-orbit P_7 certificates.

Independently verifies balance (173), switch (104), local7 (2,717), and the compressed
s = 2 (9 leaves), s = 3 (297 leaves), and s = 4 (46,794 leaves) sharp +2 proof trees using
arbitrary-precision Python integers (zero floating point, zero third-party packages).
"""
import gzip
import json
import sys
from itertools import combinations_with_replacement as rep
from pathlib import Path

FANO = (7, 25, 97, 42, 82, 76, 52)
F3D = set(FANO[1:])
SWITCH_MASKS = set(FANO[1:]) | {120, 15, 23, 39, 71, 127}
MAX_WEIGHT = 10**17


def loads(ms):
    return [sum(1 for m in ms if ((m >> j) & 1) == 0) for j in range(7)]


def verify_balance(path: Path):
    need = set()
    for b, hmax in ((4, 7), (6, 6)):
        for ln in range(1, hmax + 1):
            for es in rep((1, 2, 3), ln):
                tail = sum(es[: ln - b]) if ln > b else 0
                if tail < 4:
                    need.add((b, es))
    b4 = b6 = 0
    for raw in path.read_text(encoding="utf-8").splitlines():
        if not raw.strip():
            continue
        vals = list(map(int, raw.split()))
        b, ln = vals[0], vals[1]
        es = tuple(vals[2 : 2 + ln])
        need.remove((b, es))
        rest = vals[2 + ln :]
        pos = 0
        row_losses = [[] for _ in range(4)]
        for e in es:
            cnt = (3 * e + 1) // 2
            ws = rest[pos : pos + cnt]
            pos += cnt
            assert len(ws) == cnt and set(ws) <= F3D
            ld = loads(ws)
            assert min(ld[:3]) >= e
            for j in range(4):
                loss = cnt - ld[j + 3]
                assert 4 * loss <= 3 * e + 5
                row_losses[j].append(loss)
        assert pos == len(rest)
        bound = (3 * sum(es)) // 4 + 2
        for j in range(4):
            assert sum(sorted(row_losses[j], reverse=True)[:b]) <= bound
        if b == 4:
            b4 += 1
        else:
            b6 += 1
    assert not need
    return {"b4": b4, "b6": b6, "total": b4 + b6}


def verify_switch(path: Path):
    need = {
        (n, p, min((3 * n - 3 * p) // 2, (6 * n - 3 * p - 2) // 8))
        for n in range(1, 14)
        for p in range(n + 1)
        if 6 * n >= 3 * p + 2
    }
    cnt = 0
    for raw in path.read_text(encoding="utf-8").splitlines():
        if not raw.strip():
            continue
        vals = list(map(int, raw.split()))
        n, p, q = vals[0], vals[1], vals[2]
        need.remove((n, p, q))
        ms = vals[3:]
        assert len(ms) <= n and set(ms) <= SWITCH_MASKS
        ld = loads(ms)
        assert all(ld[j] >= (p if j < 3 else q) for j in range(7))
        cnt += 1
    assert not need
    return cnt


def verify_local7(path: Path):
    need = set()
    for n in range(1, 22):
        for p in range(n + 1):
            for q in range(n + 1):
                r = min(n, 2 * n - 2 * p, 2 * n - 2 * q, 4 * n - 4 * p - 2 * q - 2)
                if r >= 0:
                    need.add((n, p, q, r))
    cnt = 0
    for raw in path.read_text(encoding="utf-8").splitlines():
        if not raw.strip():
            continue
        vals = list(map(int, raw.split()))
        assert len(vals) == 11
        n, p, q, t = vals[:4]
        need.remove((n, p, q, t))
        mult = vals[4:]
        assert min(mult) >= 0 and sum(mult) <= n
        ld = [sum(mult[k] for k in range(7) if ((FANO[k] >> j) & 1) == 0) for j in range(7)]
        dem = (p, p, q, p, q, t, p)
        assert all(ld[j] >= dem[j] for j in range(7))
        cnt += 1
    assert not need
    return cnt


def verify_tree(path: Path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as f:
        hdr = f.readline().strip()
        assert hdr.startswith("H S=")
        parts = dict(tok.split("=", 1) for tok in hdr.split()[1:])
        S = int(parts["S"])
        indB = int(parts.get("indB", "0"))
        assert S in (2, 3, 4) and (indB in (0, 1)) and (not indB or S == 4)

        G0 = 12 if S == 4 else 2 + S
        pairvar = {}
        if S == 4:
            pid = 6
            for i in range(4):
                for j in range(i + 1, 4):
                    pid += 1
                    pairvar[(i, j)] = pid

        def X(i, t):
            return G0 + 1 + i * (S + 1) + t

        def NV(i):
            return G0 + 1 + i * (S + 1) + S

        rows = [None]
        for t in range(S - 1):
            rows.append(((3 + t, 1), (4 + t, -1)))
        rows.append(((1, 9), (2, -1)))
        rows.append(((1, 2), (2, -2), (2 + S, 1)))
        if S == 2:
            rows.append(((1, 1), (2, 3), (3, -1), (4, -1)))
        elif S == 3:
            rows.append(((1, -3), (2, 3), (3, -1), (4, -1), (5, -1)))
        else:
            for i in range(4):
                for j in range(i + 1, 4):
                    bv = pairvar[(i, j)]
                    rows.append(((1, -4), (bv, 1), (3 + i, -1), (3 + j, -1)))
                    rows.append(((3 + j, 1), (bv, -1)))
                    if indB:
                        rows.append(((1, -4), (2, -3), (bv, 1)))
                    if i == 0:
                        rem = tuple(t for t in range(1, 4) if t != j)
                        rows.append(((1, 1), (2, 3), (bv, -1), (pairvar[rem], -1)))

        def parse_menu(nm):
            k = nm[0]
            if k == "h":
                assert len(nm) == 2
                a = int(nm[1]); assert 0 <= a < S
                return [([(a, 3)], 2, 1)]
            if k == "d":
                assert len(nm) == 1 + S
                cs = [int(c) for c in nm[1:]]
                assert all(0 <= c <= 3 for c in cs) and sum(cs) == 7
                return [([(t, c) for t, c in enumerate(cs) if c], 3, 1)]
            if k in ("p", "w"):
                assert len(nm) == 3
                a, b = int(nm[1]), int(nm[2])
                assert 0 <= a < S and 0 <= b < S and a != b
                if k == "p":
                    return [([(a, 6), (b, 5)], 5, 1)]
                return [([(a, 3), (b, 2)], 3, 1), ([(a, 3), (b, 8)], 6, -1)]
            if k == "t":
                assert len(nm) == 4 and nm[1] == "3"
                a, b = int(nm[2]), int(nm[3])
                assert 0 <= a < S and 0 <= b < S and a != b
                return [([(a, 4)], 3, 1), ([(a, 8), (b, 9)], 9, -1)]
            if k == "f":
                assert len(nm) == 4 and S >= 3
                a, b, c = int(nm[1]), int(nm[2]), int(nm[3])
                assert len({a, b, c}) == 3 and all(0 <= v < S for v in (a, b, c))
                return [([(a, 2), (c, 1)], 2, 1), ([(b, 2), (c, 1)], 2, 1), ([(a, 4), (b, 2), (c, 1)], 4, -1)]
            raise ValueError(f"unknown menu {nm}")

        def fpm(coeffs, D, g, u0_ge1):
            sc = sum(c for _, c in coeffs)
            lim = D if (u0_ge1 and D + g >= 1) else (D + min(0, g - 1))
            m = 0
            for t, c in coeffs:
                if c > 0 and sc - c <= lim:
                    m |= 1 << t
            return m

        st = dict(S=S, indB=indB, nodes=0, leaves=0, G=0, M=0, I=0,
                  weights=0, max_depth=0, max_classes=0, max_weight=0)
        full_mask = (1 << S) - 1

        def visit(m, dep, act, zro, u0_ge1):
            assert m <= 18 and dep <= 180 and len(rows) <= 1600
            raw = f.readline()
            assert raw and len(raw) >= 3 and raw[1] == " "
            toks = raw.split()
            op = toks[0]
            st["nodes"] += 1
            if dep > st["max_depth"]:
                st["max_depth"] = dep
            if m > st["max_classes"]:
                st["max_classes"] = m
            nvars = G0 + m * (S + 1)

            if op == "L":
                nums = [int(x) for x in toks[1:]]
                assert nums and len(nums) % 2 == 0
                prev = 0
                acc = [0] * (nvars + 1)
                for idx, w in zip(nums[::2], nums[1::2]):
                    assert prev < idx < len(rows) and 0 < w <= MAX_WEIGHT
                    prev = idx
                    st["weights"] += 1
                    if w > st["max_weight"]:
                        st["max_weight"] = w
                    for slot, c in rows[idx]:
                        acc[slot] += w * c
                assert acc[1] > 0 and all(acc[j] >= 0 for j in range(2, nvars + 1))
                st["leaves"] += 1
                return

            saved = len(rows)
            if op == "G":
                st["G"] += 1
                assert len(toks) == 3
                ci, mask = int(toks[1]), int(toks[2])
                assert 0 <= ci < m and 0 < mask <= full_mask
                sz = mask.bit_count()
                assert (mask & zro[ci]) == 0 and not (sz == 1 and (mask & act[ci]))
                unk = mask & ~act[ci]
                for h in range(S):
                    if (unk >> h) & 1:
                        a2, z2 = list(act), list(zro)
                        for j in range(h):
                            if (unk >> j) & 1:
                                rows.append(((1, 4), (X(ci, j), -1)))
                                rows.append(((X(ci, j), 1), (3 + j, 1), (NV(ci), -1)))
                                a2[ci] |= 1 << j
                        rows.append(((X(ci, h), 1),))
                        z2[ci] |= 1 << h
                        visit(m, dep + 1, a2, z2, u0_ge1)
                        del rows[saved:]
                for h in range(S):
                    if (mask >> h) & 1:
                        a2 = list(act)
                        for j in range(S):
                            if ((mask >> j) & 1) and j != h:
                                if j < h:
                                    rows.append(((1, 4), (X(ci, h), 1), (X(ci, j), -1)))
                                else:
                                    rows.append(((X(ci, h), 1), (X(ci, j), -1)))
                        if not ((act[ci] >> h) & 1):
                            rows.append(((1, 4), (X(ci, h), -1)))
                        if sz >= 2:
                            for j in range(S):
                                if (unk >> j) & 1:
                                    rows.append(((X(ci, j), 1), (3 + j, 1), (NV(ci), -1)))
                        a2[ci] |= mask
                        if sz == 1:
                            rows.append(((X(ci, h), 1), (NV(ci), -1), (3 + h, 1)))
                        elif sz == 2 and S == 4:
                            bs = tuple(t for t in range(4) if (mask >> t) & 1)
                            rows.append(((X(ci, h), 1), (NV(ci), -1), (pairvar[bs], 1)))
                        elif sz == S - 1:
                            o = (full_mask ^ mask).bit_length() - 1
                            rows.append(((1, 1), (2, 3), (3 + o, -1), (X(ci, h), 1), (NV(ci), -1)))
                        else:
                            assert sz == S
                            rows.append(((1, 5), (2, 3), (X(ci, h), 1), (NV(ci), -1)))
                        visit(m, dep + 1, a2, zro, u0_ge1)
                        del rows[saved:]
            elif op == "M":
                st["M"] += 1
                assert len(toks) == 2
                for coeffs, D, g in parse_menu(toks[1]):
                    fp = fpm(coeffs, D, g, u0_ge1)
                    for i in range(m + 1):
                        a2 = list(act) + ([0] if i == m else [])
                        z2 = list(zro) + ([0] if i == m else [])
                        if i == m:
                            rows.append(((1, 4), (NV(m), -1)))
                            for t in range(S):
                                rows.append((((1, 4), (X(m, t), 1), (NV(m), -1)) if u0_ge1 else ((X(m, t), 1), (NV(m), -1))))
                                rows.append(((2, -4),) + tuple((X(l, t), 1) for l in range(m + 1)))
                        for j in range(i):
                            rows.append(((1, 4 * (1 - g)), (NV(j), -D)) + tuple((X(j, t), c) for t, c in coeffs))
                        rows.append(((1, 4 * g), (NV(i), D)) + tuple((X(i, t), -c) for t, c in coeffs))
                        newly = fp & ~a2[i]
                        for t in range(S):
                            if (newly >> t) & 1:
                                rows.append(((1, 4), (X(i, t), -1)))
                                rows.append(((X(i, t), 1), (3 + t, 1), (NV(i), -1)))
                                a2[i] |= 1 << t
                        visit(m + (1 if i == m else 0), dep + 1, a2, z2, u0_ge1)
                        del rows[saved:]
            elif op == "I":
                st["I"] += 1
                assert len(toks) == 3
                vid, cut = int(toks[1]), int(toks[2])
                assert 2 <= vid <= nvars and 0 <= cut <= 1000
                sc = 1 if vid == 2 else 4
                rows.append(((vid, 1), (1, -sc * cut)))
                visit(m, dep + 1, act, zro, u0_ge1)
                del rows[saved:]
                rows.append(((vid, -1), (1, sc * (cut + 1))))
                u2 = u0_ge1 or (vid == 3)
                if not u0_ge1 and u2:
                    for ci in range(m):
                        for t in range(S):
                            rows.append(((1, 4), (X(ci, t), 1), (NV(ci), -1)))
                visit(m, dep + 1, act, zro, u2)
                del rows[saved:]
            else:
                raise ValueError(f"unknown op {op}")

        visit(0, 0, [], [], False)
        assert f.readline() == ""
        return st


def main():
    assert len(sys.argv) == 7, "usage: verify_independent.py <balance> <switch> <local7> <s2> <s3> <s4>"
    out = {
        "balance": verify_balance(Path(sys.argv[1])),
        "switch_count": verify_switch(Path(sys.argv[2])),
        "local7_count": verify_local7(Path(sys.argv[3])),
        "s2": verify_tree(Path(sys.argv[4])),
        "s3": verify_tree(Path(sys.argv[5])),
        "s4": verify_tree(Path(sys.argv[6])),
        "verdict": "PASS",
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
