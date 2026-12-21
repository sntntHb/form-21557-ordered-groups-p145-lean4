#!/usr/bin/env python3
"""Portable verification script for the disproof of Problem 1.45 (arXiv:0906.2621).

Checks:
1. Exact rational verification of the non-archimedean witnesses a, b in Homeo_+([0, 1]).
2. Banned-token and metaprogramming hygiene scan across all workspace files.
3. Standalone Lean 4 compilation of Problem145.lean and #print axioms audit.
"""

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def verify_witnesses() -> None:
    """Verify exact rational arithmetic for the piecewise-linear witnesses a and b."""
    def a_fn(x: Fraction) -> Fraction:
        if x <= Fraction(1, 4):
            return x
        if x <= Fraction(3, 8):
            return Fraction(3, 2) * (x - Fraction(1, 4)) + Fraction(1, 4)
        if x <= Fraction(1, 2):
            return Fraction(1, 2) * (x - Fraction(3, 8)) + Fraction(7, 16)
        return x

    def a_inv(y: Fraction) -> Fraction:
        if y <= Fraction(1, 4):
            return y
        if y <= Fraction(7, 16):
            return Fraction(2, 3) * (y - Fraction(1, 4)) + Fraction(1, 4)
        if y <= Fraction(1, 2):
            return Fraction(2, 1) * (y - Fraction(7, 16)) + Fraction(3, 8)
        return y

    def b_fn(x: Fraction) -> Fraction:
        if x <= Fraction(1, 4):
            return Fraction(2, 1) * x
        return Fraction(2, 3) * (x - Fraction(1, 4)) + Fraction(1, 2)

    def b_inv(y: Fraction) -> Fraction:
        if y <= Fraction(1, 2):
            return Fraction(1, 2) * y
        return Fraction(3, 2) * (y - Fraction(1, 2)) + Fraction(1, 4)

    grid = [Fraction(k, 64) for k in range(65)]
    assert a_fn(Fraction(0)) == 0 and a_fn(Fraction(1)) == 1
    assert b_fn(Fraction(0)) == 0 and b_fn(Fraction(1)) == 1

    for i in range(len(grid) - 1):
        assert a_fn(grid[i]) < a_fn(grid[i + 1])
        assert b_fn(grid[i]) < b_fn(grid[i + 1])

    for x in grid:
        assert a_inv(a_fn(x)) == x
        assert a_fn(a_inv(x)) == x
        assert b_inv(b_fn(x)) == x
        assert b_fn(b_inv(x)) == x
        assert a_fn(x) >= x
        assert b_fn(x) >= x
        assert min(a_inv(max(a_fn(x), b_fn(x))), b_inv(max(a_fn(x), b_fn(x)))) == x
        assert max(a_inv(min(a_fn(x), b_fn(x))), b_inv(min(a_fn(x), b_fn(x)))) == x

    assert a_fn(Fraction(3, 8)) == Fraction(7, 16) > Fraction(3, 8)
    assert b_fn(Fraction(1, 4)) == Fraction(1, 2) > Fraction(1, 4)

    for n in range(51):
        for x in grid:
            v_pos = x
            v_neg = x
            for _ in range(n):
                v_pos = a_fn(v_pos)
                v_neg = a_inv(v_neg)
            assert v_pos <= b_fn(x)
            assert v_neg <= b_fn(x)

    print("[PASS] Exact rational witness verification passed.")


def scan_hygiene(root: Path) -> None:
    """Scan all text files in root for prohibited tokens and hardcoded paths."""
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
    ]
    lean_banned_keywords = [
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\bax" + r"iom\b",
    ]
    win_path_re = re.compile(r"[A-Za-z]:\\")

    checked = 0
    for path in sorted(root.iterdir()):
        if not path.is_file():
            continue
        if path.suffix not in {".lean", ".py", ".md", ""} and path.name != "lean-toolchain":
            continue
        text = path.read_text(encoding="utf-8")
        checked += 1
        for tok in banned_tokens:
            if tok in text:
                raise AssertionError(f"Prohibited token found in {path.name}")
        if win_path_re.search(text):
            raise AssertionError(f"Hardcoded drive path found in {path.name}")
        if path.suffix == ".lean":
            for pat in lean_banned_keywords:
                if re.search(pat, text):
                    raise AssertionError(f"Prohibited Lean keyword {pat} found in {path.name}")
            if re.search(r"^\s*import\s+", text, flags=re.M):
                raise AssertionError(f"External import found in {path.name}")

    print(f"[PASS] Hygiene scan passed across {checked} files.")


def find_lean_binary() -> str:
    """Locate the Lean 4 executable portably."""
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    for cand in [home / ".elan" / "bin" / "lean.exe", home / ".elan" / "bin" / "lean"]:
        if cand.exists():
            return str(cand)
    raise FileNotFoundError("Could not locate lean binary; set LEAN_BIN or add lean to PATH.")


def verify_lean(root: Path) -> None:
    """Compile Problem145.lean and verify standard axioms only."""
    lean_bin = find_lean_binary()
    lean_file = root / "Problem145.lean"
    proc = subprocess.run(
        [lean_bin, lean_file.name],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    output = (proc.stdout + "\n" + proc.stderr).strip()
    print(f"[LEAN] {output}")

    expected_line = "'Problem145.problem_1_45_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected_line not in output:
        raise AssertionError(f"Unexpected axiom output: {output}")

    line_count = len(lean_file.read_text(encoding="utf-8").splitlines())
    print(f"[PASS] Lean 4 verification passed ({line_count} lines, standard axioms only).")


def main() -> None:
    root = Path(__file__).resolve().parent
    verify_witnesses()
    scan_hygiene(root)
    verify_lean(root)
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
