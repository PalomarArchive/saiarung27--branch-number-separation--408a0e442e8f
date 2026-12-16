"""Compute the entire Walsh table of each small graph, independently of the proof.
Run from the repository root with Python 3.10+. No imports from the proof or audit.
"""
from collections import Counter
from pathlib import Path
import re


def graph(n, k):
    # Columns selected by the input bits. The output goes in the high k bits.
    source = "Witness" if k == 4 else "Consequences"
    path = Path(__file__).resolve().parents[1] / "BranchSeparation" / (source + ".lean")
    hit = re.search(r"def cols" + str(k) + r" : List Nat :=\s*\[([0-9,\s]+)\]",
                    path.read_text(encoding="utf8"))
    columns = list(map(int, hit[1].split(",")))[:n]
    if len(columns) != n or any(c >= 2**k for c in columns):
        raise ValueError("Column count or dimension")
    f = [0] * 2**(n+k)
    for x in range(2**n):
        y = 0
        for i, col in enumerate(columns):
            if (x >> i) & 1:
                y ^= col
        f[x + (y << n)] = 1
    return f


def walsh(f):
    h = 1
    while h < len(f):
        for start in range(0, len(f), 2*h):
            for i in range(start, start+h):
                a, b = f[i], f[i+h]
                f[i], f[i+h] = a+b, a-b
        h *= 2


def check(n, k, target):
    spectrum = graph(n, k)
    walsh(spectrum)
    if spectrum[0] != 2**n or sum(c*c for c in spectrum) != 2**(2*n+k):
        raise ValueError("Total mass or Parseval")
    weights = Counter(m.bit_count() for m, c in enumerate(spectrum) if c and m)
    if min(weights) != target or sum(weights.values()) != 2**k - 1:
        raise ValueError("Support or minimum weight")
    print(f"{n} -> {k} | {len(spectrum):,} masks | LBN {min(weights)} | "
          f"nonzero coefficients by positive weight {dict(sorted(weights.items()))}")


if __name__ == "__main__":
    for k in (4, 5):
        check(14, k, 8)
        check(15, k, 9)
