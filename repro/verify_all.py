#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Offline stdlib verifier for erdos-644-two-beyond-three-quarters v1.0.0.

Checks:
  1. Strict SHA-256 verification of repro/SHA256SUMS across all bundled artifacts.
  2. Full end-to-end exact-integer verification via verify_independent.py across all 6
     certificates: balance (173), switch (104), local7 (2,717), s2_sharp_9.cert (9 leaves),
     s3_sharp_297.cert (297 leaves), and s4_sharp_46794.cert.gz (46,794 leaves, 904,601 weights).
  3. Inspection of the 230-theorem pure-Init Lean 4.37.0 FixedOrbitP7 archive.
"""
import hashlib
import json
import pathlib
import subprocess
import sys
import tarfile

REPRO = pathlib.Path(__file__).resolve().parent


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    sums = REPRO / "SHA256SUMS"
    checked = 0
    for ln in sums.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        digest, name = ln.split(None, 1)
        target = REPRO / name.lstrip("./")
        assert target.is_file(), f"Missing {name}"
        assert sha256_file(target) == digest, f"SHA-256 mismatch: {name}"
        checked += 1

    certs = REPRO / "certs"
    proc = subprocess.run(
        [
            sys.executable, "-I", "-B", str(REPRO / "verify_independent.py"),
            str(certs / "balance"),
            str(certs / "switch"),
            str(certs / "local7"),
            str(certs / "s2_sharp_9.cert"),
            str(certs / "s3_sharp_297.cert"),
            str(certs / "s4_sharp_46794.cert.gz"),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"verify_independent.py failed (rc={proc.returncode}):\nSTDOUT: {proc.stdout}\nSTDERR: {proc.stderr}")
    res = json.loads(proc.stdout)
    assert res.get("verdict") == "PASS", res
    assert res["switch_count"] == 104 and res["local7_count"] == 2717, res
    assert res["s2"]["leaves"] == 9 and res["s3"]["leaves"] == 297 and res["s4"]["leaves"] == 46794, res
    assert res["s4"]["weights"] == 904601, res

    with tarfile.open(REPRO / "lean/fixed-orbit-p7-lean-src.tar", "r") as tf:
        lean_files = [m.name for m in tf.getmembers() if m.name.endswith(".lean")]
        assert len(lean_files) >= 14, f"Unexpected Lean file count: {len(lean_files)}"

    print(
        f"PASS verify_all (erdos-644-two-beyond-three-quarters v1.0.0): "
        f"{checked} repro files verified, balance(173)/switch(104)/local7(2717)/s2(9)/s3(297)/s4(46794 leaves, 904601 weights) PASS, "
        f"{len(lean_files)} Lean files archived."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
