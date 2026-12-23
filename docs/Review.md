# Review notes

Prepared 16 December 2026 for version 1.0.0. The section on verification was updated on 23 December 2026 for Lean 4.38.0-rc2. This is a record of internal checks and a guide for reviewers. No independent human referee report is claimed.

## What the question asks

[Definition 3, page 5](https://opencryptology.org/2026/3157.pdf#page=5) optimizes over maps of binary vector spaces. [Section 3.2 and Open Problem 1, page 13](https://opencryptology.org/2026/3157.pdf#page=13) compare maxima in opposite directions. The paper uses $m$ for the smaller dimension, called $k$ here. Its Table 1 lists the ranges 8–9 and 9–10 for the entries in rows 14 and 15, in columns 4 and 5. The [record](https://opencryptology.org/2026/3157) displayed the 4 December version at the time of this review.

Read [Challenge.lean](../Challenge.lean), which contains every definition and target statement and no proofs. A nonzero differential occurs exactly when a pair of distinct inputs realizes it. The sum of input and output weights of the differential is the distance between the two graph rows. For the other direction take the parity specified by the input and output masks. The signed sum in `LB` is its Walsh coefficient. A mask with zero input and nonzero output is allowed. The zero pair is excluded. The letters “linear” refer to this mask test even when the map is nonlinear.

* `OptD` and `OptL` require a witness at the indicated value and rule out the next integer for **every** competing map.
* `Gap` gives a cutoff attained on the differential side and impossible on the linear side. One such cutoff suffices for the original existence question.
* `Same` compares attainability at every integer cutoff. The threshold quantifies over positive $k$ and asks whether *some* $n\ge k$ has unequal optima. It says nothing about a gap at every larger dimension.
* `ArrayOfStrength` in [Consequences](../BranchSeparation/Consequences.lean) uses nonnegative integer multiplicities, positive total mass and equal counts on every projection of at most the given size. `uniform_vanish` derives the vanishing condition used for arrays. `to_array` takes the graph condition directly to the same vanishing condition. The proof needs no converse asserting that every orthogonal array is a graph.

## Match the normalization

Let $Q=2^L$ and let $T$ be the number of rows. The hand proof uses density $p=T/Q$, uniform inner products and normalized Fourier coefficients. Lean uses integer sums. In [Variance](../BranchSeparation/Variance.lean) put $a=\lfloor4dT/Q\rfloor$ and $r=4dT-aQ$. Multiplying equation (1) of the [proof](Proof.md) by $LQ^2$ gives exactly `Branch.variance`. The constant in `Cap` is eight times the floor in that equation. At $(L,d)=(19,10)$ it is 160. This gives the precise numerical bound used below.

At density $1/16$, the edge mean is $5/2$ at length 19. The lower and upper bounds on variance are $1/4$ and $5/38$. For length 34 the mean is $9/2$ and the upper bound is $4/17$. Complementing the appended rows excludes lengths 18 and 33. The row count at length 19 obeys $p\ge19/280$. Since the index is an integer and $1024\cdot19/280$ lies strictly between 69 and 70, the index is at least 70. Doubling from length 18 preserves the index.

The last page of the note rederives the length-19 contradiction using a cubic. The eigenvalues allowed outside the constant component are odd and at most −1. The cubic has roots −11, −9 and −1. Its sign gives an upper bound of $525/4$ against a lower bound of $267/2$. This is a second algebraic calculation using the same integrality principle. The kernel proof uses the general edge inequality.

## Earlier work and priority

| Source | What is already present |
| --- | --- |
| [Gunuganti, 2026, earlier archive](https://doi.org/10.5281/zenodo.25254940) and [word table](https://github.com/saiarung27/branch-number-4/blob/main/Branch/Hadamard.lean) | The original systematic 16-word examples for distances 9 and 10. The current package checks these data again. |
| [Guerrini, Meneghetti and Sala, §§V–VII](https://arxiv.org/pdf/1506.03227#page=15) | Small-dimensional Griesmer results and the simplex plus Hadamard method. Their §VII includes the parameters of the length-34 code and its length-33 puncturing. Their comparison is with linear codes. The reversed branch-number question permits arbitrary maps. |
| [Bierbrauer, Gopalakrishnan and Stinson](https://doi.org/10.1137/S0895480194270950) | Classical linear programming bounds for orthogonal arrays. The first-moment bound alone gives $p\ge1/20$ for length 19 and strength 9, allowing $p=1/16$. |
| [Krotov, Özbudak and Potapov, Example 2](https://arxiv.org/pdf/2411.16559#page=15) | A polynomial bound for even length $2m$ and strength $m-1$. With $m=9$ its stated lower bound on density is $1/(9(5/\sqrt3+2))$, below $1/16$. |
| [Boyvalenkov, Marinova and Stoyanova, Table 1](https://arxiv.org/pdf/1604.06117#page=13) | The displayed minimum-index table stops at 16 columns. There is no length-18 cell in that table. |
| [Potapov, chapter 10](https://arxiv.org/pdf/2609.09225#page=108) | Background on high-strength arrays and the Fon-Der-Flaass bound. The strengths 8 and 9 here fall below that high-strength regime. |

Searches covered the problem title, author names, MLBN and MDBN, systematic and nonlinear code bounds, orthogonal arrays at both sets of parameters, correlation immunity, resilient functions, and bounds using cube spectra. The search included public web results, IACR and Open Cryptology records, arXiv, and indexed GitHub and Zenodo material. No earlier resolution of the reversed-dimension question was identified. Unindexed manuscripts, alternate terminology and more general results remain possible. In particular, priority of the variance inequality as a standalone array bound is unresolved. Please flag any related earlier result.

## What was verified

* The [recorded run](../audit/verified.txt) starts from an empty build cache. Lake builds the thirteen component modules and the root module. The audit requires the axiom lists of the twelve headline declarations to be exactly `propext`, `Classical.choice` and `Quot.sound`. It also checks the expanded targets and replays the exported proofs with Lean's own kernel.
* [Faithful.lean](../BranchSeparation/Faithful.lean) proves that `cube` lists each word once, that `chi` is the parity character, and that `DB` is the usual condition on nonzero differentials.
* Comparator accepts [Solution.lean](../Solution.lean) as a proof of the twelve statements in [Challenge.lean](../Challenge.lean). The exported solution is also accepted by `con-ron`, a second kernel shipped with Lean.
* The negative control first accepts unchanged [test statements](../audit/Control.lean). Six changes then force failures on the expected lines, including two corrupted witness tables, three inflated distances or mask weights, and a lowered multiplier cap. A seventh change to an audit statement is detected by its hash. The last check detects drift. It does not imply that the changed statement is false.
* [Python checks](../audit/check.py) compare the stored witness integers with a separate copy, enumerate distances, reconstruct generator columns, derive multipliers directly from the local count and check the cubic. They generate the order-36 Paley matrix and reproduce the Lean seed. The tensor construction is checked for dimensions 5 through 8. Lean proves the family for every dimension from 5 onward by doubling the seed, without invoking a Hadamard existence theorem.
* [The full transform](../audit/spectra.py) constructs the actual graph indicators for four maps and evaluates all their Walsh coefficients without using the mask formula. The input columns come from the submitted Lean witnesses. The following output omits the zero mask only in the weight histograms.

```text
14 -> 4 | 262,144 masks | LBN 8 | nonzero coefficients by positive weight {8: 1, 9: 6, 10: 6, 11: 2}
15 -> 4 | 524,288 masks | LBN 9 | nonzero coefficients by positive weight {9: 4, 10: 6, 11: 4, 12: 1}
14 -> 5 | 524,288 masks | LBN 8 | nonzero coefficients by positive weight {8: 2, 9: 12, 10: 12, 11: 4, 16: 1}
15 -> 5 | 1,048,576 masks | LBN 9 | nonzero coefficients by positive weight {9: 8, 10: 12, 11: 8, 12: 2, 16: 1}
```

## Open for external review

The primary checks for a reviewer are the unrestricted-map quantifiers, the parity extension at odd cutoffs, the row multiplicity model and the first-moment estimate. Rebuild from the archived source and inspect the statements even if the automated checks pass. The formal results imply neither exact minimum array sizes nor exact linear optima throughout the large family. Human peer review and a definitive priority assessment remain outstanding.
