# A separation of linear and differential branch numbers

**Sai Arun Gunuganti · Research preprint for review · 16 December 2026**

[![Verify proof](https://github.com/saiarung27/branch-number-separation/actions/workflows/verify.yml/badge.svg)](https://github.com/saiarung27/branch-number-separation/actions/workflows/verify.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25305131-11625f)](https://doi.org/10.5281/zenodo.25305131)

Can the best differential branch number from four bits to fourteen differ from the best linear branch number in the reverse direction? **Yes. The two values are 9 and 8.** Both optimizations allow arbitrary maps, including nonlinear ones.

This answers [Open Problem 1 of Anne Canteaut and Shahram Rasoolzadeh](https://opencryptology.org/2026/3157.pdf#page=13) in the version dated 4 December 2026. The [review notes](docs/Review.md) distinguish the earlier constructions from the obstruction proved here. Priority remains unconfirmed. The work is AI-assisted and has not been peer reviewed.

[Four-page proof](docs/Proof.md) · [Illustrated guide and PDFs on Zenodo](https://doi.org/10.5281/zenodo.25305131) · [Formal statements](audit/Spec.lean) · [Audit log](audit/verified.txt) · [Citation](CITATION.cff)

## What changes on reversing the dimensions?

| Larger dimension $n$ | 14 | 15 | 29 | 30 |
| --- | ---: | ---: | ---: | ---: |
| Maximum differential branch number from 4 bits to $n$ bits | **9** | 10 | 17 | 18 |
| Maximum linear branch number from $n$ bits to 4 bits | **8** | 9 | 16 | 17 |

For every positive smaller dimension $k$, the two optima differ for **at least one** $n$ with $n\ge k$ if and only if $k\ge4$. For $k\ge5$, set $M=2^k$, $D=17M/16$ and $n=2D-2-k$. The differential optimum is $D$ and the linear optimum is at most $D-1$. For example, at $k=5$ one may take $n=61$. The proof leaves the exact linear optimum in this infinite family open.

Two additional exact linear optima are $\operatorname{MLBN}(14,5)=8$ and $\operatorname{MLBN}(15,5)=9$.

## Why the first pair works

1. **Check 16 words.** Each row from the [earlier systematic code](https://doi.org/10.5281/zenodo.25254940) retains its four input bits. Delete the high bit. The 120 distances between different rows have minimum nine. Ten would require 1,200 disagreements, but the 18 columns can supply at most 1,152.
2. **Ask for balance.** A map in the reverse direction reaching nine would give 16,384 rows of length 18, perfectly balanced on every set of eight columns. Appending a zero to each row and including its complement gives 32,768 rows of length 19 balanced on every set of nine columns.
3. **Count near an edge.** At each end of a random edge of the 19-dimensional cube, count the rows at distance at most one. Add the counts, keeping repetitions. Their sum has mean 2½. Every integer is at least ½ away from this mean, so the variance is at least ¼.
4. **Apply the balance condition.** A Fourier expansion gives variance at most $5/38$, strictly below ¼. The hypothetical table cannot exist. A linear construction attains eight.

The argument works for orthogonal arrays with repeated rows. It proves lower bounds of **17,920 rows** at length 18 and strength 8 and **35,840 rows** at length 19 and strength 9. Attainment of either bound is a separate question.

## Reproduce the checks

Use Python 3.10 or newer and [Lean with Lake](https://lean-lang.org/install/). The toolchain file pins Lean 4.29.0. The proof has no third-party Lean dependencies. Run from a clean checkout at the repository root. On Windows the Python command may be `python`.

```sh
python3 audit/verify.py
python3 audit/spectra.py
lake env leanchecker --fresh -v BranchSeparation
```

The first command ends with `AUDIT PASSED`. It checks the [frozen source hashes](audit/source.sha256), builds with warnings as errors, checks the statements and axiom lists, replays the local modules, reconstructs the finite witnesses and runs the control and negative tests. The second computes every Walsh coefficient of four small witness graphs directly. The last replays the compiled proofs in a fresh environment. Check its exit status. The [review notes](docs/Review.md) explain what each test establishes.

To inspect the hand computations using only Python, run `python3 audit/check.py` and `python3 audit/spectra.py`. To rebuild the two PDFs see [document sources](docs/Build.md).

## Where to read the formal argument

| Question | Source |
| --- | --- |
| Which maps and masks are quantified? | [Definitions](BranchSeparation/Branch.lean) and [expanded targets](audit/Spec.lean) |
| How are characters, Parseval and the integer edge count proved? | [Cube](BranchSeparation/Cube.lean), [Walsh](BranchSeparation/Walsh.lean), [Edge](BranchSeparation/Edge.lean) |
| Where are the exclusions and the exact floor in (1)? | [Arrays](BranchSeparation/Arrays.lean) and [Variance](BranchSeparation/Variance.lean) |
| How are the exact four-bit pairs checked? | [Linear maps](BranchSeparation/Linear.lean) and [witnesses](BranchSeparation/Witness.lean) |
| What proves the threshold for every positive dimension? | [Seed](BranchSeparation/Seed.lean), [family](BranchSeparation/Family.lean) and [small dimensions](BranchSeparation/Small.lean) |
| Where are the row bounds and five-output optima? | [Consequences](BranchSeparation/Consequences.lean) |

## Attribution and review

Claude suggested the problem. OpenAI Codex developed the argument, formal proofs, computations, diagrams and writing with Sai Arun Gunuganti. The author invites independent review of the definitions, proof, code and attribution. Please [open an issue](https://github.com/saiarung27/branch-number-separation/issues) with a precise statement, counterexample or earlier source.

Cite Sai Arun Gunuganti, *A separation of linear and differential branch numbers*, version 1.0.0, Zenodo (2026), [doi:10.5281/zenodo.25305131](https://doi.org/10.5281/zenodo.25305131). Original material is available under [CC BY 4.0](LICENSE).
