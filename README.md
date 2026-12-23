# A separation of linear and differential branch numbers

**Sai Arun Gunuganti · Research preprint for review · 16 December 2026**

[![Verify proof](https://github.com/saiarung27/branch-number-separation/actions/workflows/verify.yml/badge.svg)](https://github.com/saiarung27/branch-number-separation/actions/workflows/verify.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25305131-11625f)](https://doi.org/10.5281/zenodo.25305131)

Can the best differential branch number from four bits to fourteen differ from the best linear branch number in the reverse direction? **Yes. The two values are 9 and 8.** Both optimizations allow arbitrary maps, including nonlinear ones.

This answers [Open Problem 1 of Anne Canteaut and Shahram Rasoolzadeh](https://opencryptology.org/2026/3157.pdf#page=13) in the version dated 4 December 2026. The [review notes](docs/Review.md) distinguish the earlier constructions from the obstruction proved here. This preprint has not been peer reviewed. Priority remains unconfirmed.

[Four-page proof](docs/Proof.md) · [Illustrated guide and PDFs on Zenodo](https://doi.org/10.5281/zenodo.25305131) · [Formal statements](Challenge.lean) · [Audit log](audit/verified.txt) · [Citation](CITATION.cff)

## What changes on reversing the dimensions?

| Larger dimension $n$ | 14 | 15 | 29 | 30 |
| --- | ---: | ---: | ---: | ---: |
| Maximum differential branch number from 4 bits to $n$ bits | **9** | 10 | 17 | 18 |
| Maximum linear branch number from $n$ bits to 4 bits | **8** | 9 | 16 | 17 |

For every positive smaller dimension $k$, the two optima differ for **at least one** $n$ with $n\ge k$ if and only if $k\ge4$. For $k\ge5$, set $M=2^k$, $D=17M/16$ and $n=2D-2-k$. The differential optimum is $D$ and the linear optimum is at most $D-1$. For example, at $k=5$ one may take $n=61$. The proof leaves the exact linear optimum in this infinite family open.

Two additional exact linear optima are $\operatorname{MLBN}(14,5)=8$ and $\operatorname{MLBN}(15,5)=9$. Table 1 of the paper that poses the problem gives only the ranges 8–9 and 9–10 there.

## Why the question matters

Branch numbers measure how quickly an S-box spreads differences and linear masks. They matter most for ciphers whose linear layer only permutes bits, where the S-box has to provide the diffusion. The question also belongs to coding theory. The differential side asks for a systematic binary code, linear or not, with large minimum distance. The linear side asks for a systematic orthogonal array of large strength. For linear maps the two sides are exchanged by transposing the matrix, so their optima agree. The results here show that this fails once arbitrary maps are allowed. They should interest people who work on Boolean functions and S-boxes, on nonlinear codes, or on bounds for orthogonal arrays.

## Why the first pair works

1. **Check 16 words.** Each row from the [earlier systematic code](https://doi.org/10.5281/zenodo.25254940) retains its four input bits. Delete the high bit. The 120 distances between different rows have minimum nine. Ten would require 1,200 disagreements, but the 18 columns can supply at most 1,152.
2. **Ask for balance.** A map in the reverse direction reaching nine would give 16,384 rows of length 18, perfectly balanced on every set of eight columns. Appending a zero to each row and including its complement gives 32,768 rows of length 19 balanced on every set of nine columns.
3. **Count near an edge.** At each end of a random edge of the 19-dimensional cube, count the rows at distance at most one. Add the counts, keeping repetitions. Their sum has mean 2½. Every integer is at least ½ away from this mean, so the variance is at least ¼.
4. **Apply the balance condition.** A Fourier expansion gives variance at most $5/38$, strictly below ¼. The hypothetical table cannot exist. A linear construction attains eight.

The argument works for orthogonal arrays with repeated rows. The number of rows is also divisible by a power of two, and together these facts prove lower bounds of **17,920 rows** at length 18 and strength 8 and **35,840 rows** at length 19 and strength 9. Attainment of either bound is a separate question.

## Relation to earlier work

The question and the ranges in dimensions 14 and 15 come from Canteaut and Rasoolzadeh. The 16-word table comes from the author's [earlier note](https://doi.org/10.5281/zenodo.25254940). The method of joining simplex and Hadamard codes is due to [Guerrini, Meneghetti and Sala](https://arxiv.org/abs/1506.03227), whose Section VII already contains the parameters of the codes behind $n=29$ and $n=30$. The proof starts from the classical first-moment estimate for orthogonal arrays, found in [Bierbrauer, Gopalakrishnan and Stinson](https://doi.org/10.1137/S0895480194270950) and [Krotov, Özbudak and Potapov](https://arxiv.org/abs/2411.16559). That estimate alone allows the arrays excluded here.

What this project adds is the integer count at both ends of a random edge, the resulting exclusion for all maps, and the threshold. The searches listed in the [review notes](docs/Review.md) found no earlier answer to the question. They do not settle priority, and the variance inequality may be known in another form.

## Reproduce the checks

Use Python 3.10 or newer and [Lean with Lake](https://lean-lang.org/install/). The toolchain file pins Lean 4.38.0-rc2. The proof has no third-party Lean dependencies. Lean's kernel checks the finite tables by direct evaluation, without `native_decide`. Run from a clean checkout at the repository root. On Windows the Python command may be `python`.

```sh
python3 audit/verify.py
python3 audit/spectra.py
lake comparator --config comparator.json
```

The first command ends with `AUDIT PASSED`. It checks the [frozen source hashes](audit/source.sha256), builds with warnings as errors, checks the statements and axiom lists, replays the exported proofs with `leanchecker`, reconstructs the finite witnesses and runs the control and negative tests. The second computes every Walsh coefficient of four small witness graphs directly. The third ends with `Your solution is okay!`. It checks that the proofs prove exactly the statements in [Challenge.lean](Challenge.lean), from the three standard axioms only. It needs Linux with [bubblewrap](https://github.com/containers/bubblewrap), or macOS, and should be run as an ordinary user after deleting any `.lake` directory. The [review notes](docs/Review.md) explain what each test establishes.

To inspect the hand computations using only Python, run `python3 audit/check.py` and `python3 audit/spectra.py`. To rebuild the two PDFs see [document sources](docs/Build.md).

## Where to read the formal argument

| Question | Source |
| --- | --- |
| What exactly is claimed? | [Challenge.lean](Challenge.lean), which has every definition and statement and no proofs |
| Do the definitions agree with the usual ones? | [Faithful](BranchSeparation/Faithful.lean) |
| Which maps and masks are quantified? | [Definitions](BranchSeparation/Branch.lean) and [expanded targets](audit/Spec.lean) |
| How are characters, Parseval and the integer edge count proved? | [Cube](BranchSeparation/Cube.lean), [Walsh](BranchSeparation/Walsh.lean), [Edge](BranchSeparation/Edge.lean) |
| Where are the exclusions and the exact floor in (1)? | [Arrays](BranchSeparation/Arrays.lean) and [Variance](BranchSeparation/Variance.lean) |
| How are the exact four-bit pairs checked? | [Linear maps](BranchSeparation/Linear.lean) and [witnesses](BranchSeparation/Witness.lean) |
| What proves the threshold for every positive dimension? | [Seed](BranchSeparation/Seed.lean), [family](BranchSeparation/Family.lean) and [small dimensions](BranchSeparation/Small.lean) |
| Where are the row bounds and five-output optima? | [Consequences](BranchSeparation/Consequences.lean) |

## Attribution and review

The proof and formalization were developed with AI assistance. [formalization.yaml](formalization.yaml) names the models and what they were used for. The author invites independent review of the definitions, proof, code and attribution. Please [open an issue](https://github.com/saiarung27/branch-number-separation/issues) with a precise statement, counterexample or earlier source.

Cite Sai Arun Gunuganti, *A separation of linear and differential branch numbers*, version 1.0.0, Zenodo (2026), [doi:10.5281/zenodo.25305131](https://doi.org/10.5281/zenodo.25305131). The archived version 1.0.0 used Lean 4.29.0. The present files prove the same theorems with a later Lean and add three theorems about the definitions.

Copyright © 2026 Sai Arun Gunuganti. The original text, diagrams, formal proofs and verification scripts are licensed under [CC BY 4.0](LICENSE). Sources are recorded in `formalization.yaml` too.
