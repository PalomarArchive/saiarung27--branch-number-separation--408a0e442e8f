"""Finite checks for 'A separation of linear and differential branch numbers'.

Run with Python 3.10 or newer. No third-party packages are needed.
The Fourier identity and the proof for every k are given in the accompanying
note. This script checks witnesses and arithmetic, including a second way to
compute the edge multiplier directly from the integer neighborhood weights.
"""

from pathlib import Path
import re
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

# S. A. Gunuganti, Branch/Hadamard.lean, codewords, in low-nibble order.
# https://github.com/saiarung27/branch-number-4/blob/main/Branch/Hadamard.lean
WORDS = [
    358832, 193377, 386754, 199411, 71188, 249221, 398822, 317527,
    179416, 361849, 498442, 420907, 443068, 273357, 221534, 110767,
]


def check(condition, label):
    if not condition:
        raise ValueError(label)


def lean_table(name, label):
    path = Path(__file__).resolve().parents[1] / "BranchSeparation" / (name+".lean")
    pattern = r"def " + label + r" : List Nat :=\s*\[([0-9,\s]+)\]"
    values = re.search(pattern, path.read_text(encoding="utf8")).group(1)
    return [int(n) for n in values.split(",")]


def distance_counts(words):
    return Counter((x ^ y).bit_count() for x, y in combinations(words, 2))


def encode(message, columns):
    """Binary row combination of a generator matrix specified by columns."""
    return sum(((message & v).bit_count() % 2) << j for j, v in enumerate(columns))


def check_linear(columns, k, expected):
    # An invertible set of k columns gives the output mask coordinates.
    projections = {encode(b, columns[:k]) for b in range(1 << k)}
    check(len(projections) == 1 << k, "singular first block")
    weights = [encode(b, columns).bit_count() for b in range(1, 1 << k)]
    check(min(weights) == expected, "linear construction")


def check_small_codes():
    check(lean_table("Witness", "table") == WORDS, "Lean table disagrees with archived words")
    check(all(0 <= x < 2**19 and x % 16 == i for i, x in enumerate(WORDS)),
          "systematic coordinates")
    basis = [1, 2, 4, 8]
    simplex = basis + [j for j in range(1, 16) if j not in basis]
    for length in [18, 19, 33, 34]:
        initial_length = 18 if length in (18, 33) else 19
        words = [w % (1 << initial_length) for w in WORDS]
        if length > 19:
            words = [w + (encode(i, simplex) << initial_length)
                     for i, w in enumerate(words)]
        counts = distance_counts(words)
        upper = (8 * length) // 15
        check(sum(counts.values()) == 120 and min(counts) == upper, "distance")
        columns = simplex * (length // 15) + basis[:length % 15]
        check_linear(columns, 4, upper - 1)
        print(f"n={length - 4}, k=4: DBN {upper}, LBN {upper - 1}, pairs {dict(sorted(counts.items()))}")

    # Evaluate affine functions on F_2^4, starting with 0,e1,e2,e3,e4.
    actual = lean_table("Witness", "cols4")
    check(actual == simplex[4:] + basis, "four-output nonidentity columns")
    affine = [16] + [16 + j for j in simplex]
    inverse = {0: 0}
    for j, b in enumerate(affine[:5]):
        inverse.update({v ^ b: i + (1<<j) for v,i in inverse.items()})
    check(lean_table("Consequences", "cols5") == [inverse[v] for v in affine[5:] + basis],
          "affine systematic columns")
    check_linear(affine + basis[:3], 5, 8)
    check_linear(affine + basis, 5, 9)
    print("Five output bits: both linear witnesses pass.")


def edge_weights(length, i, diagonal):
    """Kernel of (I + T_i)(A + diagonal I), with T_i a bit flip."""
    weights = Counter()
    for center in [0, 1 << i]:
        weights[center] += diagonal
        for j in range(length):
            weights[center ^ (1 << j)] += 1
    return weights


def check_obstruction(length, d, k, expected_upper):
    density = Q(1, 2**k)
    diagonal = 2 * d - length
    check(diagonal >= 0, "multiplicity inequality requires nonnegative diagonal")
    moment = d * density**2 - diagonal * density / 2
    kernels = [edge_weights(length, i, diagonal) for i in range(length)]
    ratios = []
    for w in range(length + 1):
        mask = (1 << w) - 1  # Other masks of weight w permute the directions.
        amplitudes = [sum(c * (-1)**((v & mask).bit_count()) for v, c in ker.items())
                      for ker in kernels]
        average = Q(sum(a * a for a in amplitudes), length)
        check(average == Q(16 * (w - d)**2 * (length - w), length),
              f"edge multiplier at weight {w}")
        if w > d:
            ratios.append(average / (w - d))
    upper = max(ratios) * moment
    fraction = (4 * d * density) % 1
    lower = fraction * (1 - fraction)
    check(upper == expected_upper and upper < lower, "variance comparison")
    print(f"L={length}, d={d}, k={k}: variance at most {upper}, at least {lower}.")


def hadamard36():
    """Paley type II at 17. Return 36 sign rows with constant first column."""
    squares = {a*a % 17 for a in range(1, 17)}
    def entry(i, j):
        if i == j:
            return 0
        return 1 if 17 in (i, j) or (i - j) % 17 in squares else -1

    rows = []
    for i in range(18):
        plus = [entry(i, j) + int(i == j) for j in range(18)]
        minus = [entry(i, j) - int(i == j) for j in range(18)]
        rows.extend([plus + minus, minus + [-v for v in plus]])
    return [[x * row[0] for x in row] for row in rows]


def check_family():
    rows = hadamard36()
    check(all(len(row) == 36 and set(row) <= {-1, 1} for row in rows), "sign matrix")
    check(all(sum(a*b for a, b in zip(x, y)) == 0 for x, y in combinations(rows, 2)),
          "Hadamard orthogonality")
    seed = lean_table("Seed", "seedRows")
    nonunit = [i for i in range(1,32) if i.bit_count()>1]
    for i,row in enumerate(rows[:32]):
        tail = sum(int(v < 0) << j for j,v in enumerate(row[1:]))
        check(seed[i] == encode(i, nonunit) + (tail << 26), "Paley seed differs from Lean")
    for k in range(5, 9):
        size = 2**k
        d = 17 * size // 16
        length = 2 * d - 2
        code = []
        for i, row in enumerate(rows[:size]):
            tail = sum(int(v < 0) << j for j, v in enumerate(row[1:]))
            code.append(encode(i, range(1, size)) + (tail << (size - 1)))
        check(len(code) == size and max(code) < 2**length, "family parameters")
        check(distance_counts(code) == {d: size*(size - 1)//2}, "equidistance")
        check(length * size // (2 * (size - 1)) == d, "pair bound")
        check(Q((d - 2)**2, 4 * length * size) < Q(17, 128) < Q(3, 16), "family bound")
        print(f"k={k}: verified {size} systematic words of length {length}, distance {d}.")
        rows = [row + [s*x for x in row] for s, row in product([1, -1], rows)]


if __name__ == "__main__":
    check_small_codes()
    check_obstruction(19, 10, 4, Q(5, 38))
    check_obstruction(34, 18, 4, Q(4, 17))
    check_obstruction(66, 34, 5, Q(4, 33))
    check_family()
    for w in range(10,20):
        eigen = 19-2*w
        factorized = 2*(eigen+1)*(eigen+9)*(eigen+11)
        direct = 2*(eigen+1)**2*(eigen+19)+160*(eigen+1)
        check(factorized == direct <= 0, "cubic sign at weight "+str(w))
    check(2*20*28*30 == 33600, "constant eigenvalue")
    check(Q(33600,256) < Q(19*13,2) + 10, "integer count contradiction")
    print("All finite checks passed.")
