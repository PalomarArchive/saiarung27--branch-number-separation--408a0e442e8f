# A separation of linear and differential branch numbers

**Sai Arun Gunuganti** · 16 December 2026 · [Version 1.0.0](https://doi.org/10.5281/zenodo.25305131)

**Abstract.** Canteaut and Rasoolzadeh ask whether the two optimal branch numbers can differ when the dimensions are reversed [1, Open Problem 1]. For a fixed smaller dimension $k$, we prove that a separation occurs for some $n\ge k$ if and only if $k\ge4$. We bound the variance of an integer count on edges of the binary cube. This rules out the required orthogonal arrays, even with repeated rows.

**Theorem 1.** For four bits on the smaller side, the following maxima are exact.

| Larger dimension $n$ | $14$ | $15$ | $29$ | $30$ |
|:---|---:|---:|---:|---:|
| Differential $\operatorname{MDBN}(4,n)$ | $9$ | $10$ | $17$ | $18$ |
| Linear $\operatorname{MLBN}(n,4)$ | $8$ | $9$ | $16$ | $17$ |

## Graphs and masks

Write $L=n+k$. The differential branch number of $F:\mathbb F_2^k\to\mathbb F_2^n$ is the minimum Hamming distance of its graph. The linear branch number of $G:\mathbb F_2^n\to\mathbb F_2^k$ is the least positive weight of a mask $(a,b)$ for which

$$
\sum_{x\in\mathbb F_2^n}(-1)^{a\cdot x+b\cdot G(x)}\ne 0.
$$

The maxima range over all maps in the indicated direction [1, Definition 3 and §3.2]. Thus $\operatorname{LBN}(G)\ge d$ precisely when every projection of its graph onto at most $d-1$ coordinates is uniform. Indeed, the sums above give the character sums of each projection, and vanishing of its nonconstant sums is equivalent to uniformity by Fourier inversion. This is a binary orthogonal array of strength at least $d-1$ and density $2^{-k}$ in the $L$-cube.

## Witnesses and the differential upper bound

Use the length-19 words of Gunuganti [2], in decimal. Their four low bits give the input $0,\ldots,15$ in order. The high bits are the output.

$$
\begin{array}{rrrrrrrr}
358832&193377&386754&199411&71188&249221&398822&317527\\
179416&361849&498442&420907&443068&273357&221534&110767
\end{array}
$$

Of the 120 unordered pairs, 117 have distance 10, two have distance 12 and one has distance 14. Deleting the highest bit gives distance at least 9. Appending the 15 nonzero linear forms of the four input bits adds exactly 8 to every pair distance, giving lengths 33 and 34, also covered by [4, §VII]. Each coordinate separates at most $8\cdot8=64$ pairs, so the minimum distance is at most $\lfloor 64L/120\rfloor$. This proves the differential row.

For the linear lower bounds, start with all nonzero four-bit columns, the four unit columns first, then append the first three or all four unit columns. For lengths 33 and 34 append a second full set of 15 columns. Each full set contributes weight 8 to every nonzero row combination. The extra unit columns give minimum additional weight 0 or 1. Write the resulting matrix as $[I_4\mid P]$. For $G(x)=Px$ the masks with nonzero sum are exactly $(P^\top b,b)$. Their minimum positive weight proves the claimed lower bounds.

---

## An integer count on edges of the cube

**Lemma.** Let $L,d$ be positive integers with $L/2\le d\le L$. For a nonempty binary orthogonal array of length $L$ and strength at least $d-1$, let $f$ count row multiplicities. Set $p=2^{-L}\sum_x f(x)$ and write $\alpha=\{4dp\}$ for the fractional part. Then

$$
\alpha(1-\alpha)\ \le\ \frac{16}{L}\left\lfloor\frac{(L-d)^2}{4}\right\rfloor
\left(dp^2-\frac{2d-L}{2}p\right). \tag{1}
$$

**Proof.** Use the uniform inner product on the cube. Set $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$, $\widehat f(S)=\langle f,\chi_S\rangle$ and $W_j=\sum_{|S|=j}\widehat f(S)^2$. We have $W_0=p^2$ and $W_j=0$ for $1\le j<d$. Let $Af(x)=\sum_{i=1}^L f(x+e_i)$. Since $A\chi_S=(L-2|S|)\chi_S$, Parseval gives

$$
\begin{aligned}
\sum_{j\ge d}(j-d)W_j
&= dp^2-\frac{2d-L}{2}\langle f,f\rangle-\frac12\langle f,Af\rangle\\
&\le dp^2-\frac{2d-L}{2}p .
\end{aligned} \tag{2}
$$

Here $f$ takes nonnegative integer values, so $f^2\ge f$ and $\langle f,Af\rangle\ge0$. This is the first-moment estimate underlying the Bierbrauer-Friedman bound [3]. The additional constraint comes from counting at both ends of a random edge.

Choose $X$ uniformly on the cube and $i$ independently and uniformly in $\{1,\ldots,L\}$. Put $g=(A+(2d-L)I)f$ and $Z=g(X)+g(X+e_i)$. This is an integer of mean $4dp$, even conditional on $i$. For $a=\lfloor4dp\rfloor$, the product $(Z-a)(Z-a-1)$ is nonnegative. Taking expectations gives $\operatorname{Var}Z\ge\alpha(1-\alpha)$.

The operator defining $g$ has multiplier $2(d-j)$ at weight $j$. Adding across direction $i$ multiplies that component by $1+(-1)^{\mathbf1_{i\in S}}$, whose square averages to $4(L-j)/L$. The conditional means are identical, so averaging Parseval over directions gives

$$
\operatorname{Var}Z=\frac{16}{L}\sum_{j\ge d}(j-d)^2(L-j)W_j.
$$

For integer $d\le j\le L$, $(j-d)(L-j)\le\lfloor(L-d)^2/4\rfloor$. Apply (2) to obtain (1). $\square$

## Completing Theorem 1

At $p=1/16$ the right side of (2) is $1/128$ in both cases below. When $(L,d)=(19,10)$, $g(x)$ simply counts the rows at distance at most one from $x$, including multiplicities.

| $(L,d)$ | $\mathbb E Z$ | $\lfloor(L-d)^2/4\rfloor$ | Lower bound | Upper bound |
|:---|---:|---:|---:|---:|
| $(19,10)$ | $5/2$ | $20$ | $1/4$ | $5/38$ |
| $(34,18)$ | $9/2$ | $64$ | $1/4$ | $4/17$ |

Since $d$ is even in each case, an array of length $L-1$ and strength $d-2$ would give one of length $L$ and strength $d-1$ at the same density. Replace every row $x$ by $(x,0)$ and $(\bar x,1)$, where $\bar x$ flips all bits. Odd-weight sums cancel. For a nonzero even weight at most $d-1$, the old part of the mask has weight between 1 and $d-2$, so its sum vanishes. This also excludes $(18,9)$ and $(33,17)$, proving the linear upper bounds. $\square$

---

## The threshold for a separation

**Theorem 2.** For every $k\ge5$, put $M=2^k$, $D=17M/16$, $L=2D-2$ and $n=L-k$. Then

$$
\operatorname{MDBN}(k,n)=D\quad\text{and}\quad \operatorname{MLBN}(n,k)\le D-1.
$$

**Construction.** We adapt the simplex and Hadamard construction of Guerrini, Meneghetti and Sala [4, §VII]. For a Hadamard matrix of order $H=9M/8$, tensor the order-36 Paley type II matrix [5] with the Sylvester matrix of order $2^{k-5}$. Normalize the first column to all $+1$, take $M$ rows and delete that column. Encode the signs as bits. Any two rows differ in $H/2$ positions by orthogonality.

Label the rows by $k$-bit inputs. Prepend all $M-1$ nonzero linear forms of the label, coordinate forms first. The resulting code is systematic. Each pair differs in $M/2$ prepended bits. The length is $M+H-2=L$ and every distance is $(M+H)/2=D$. Pair counting gives the matching upper bound $\lfloor LM/(2(M-1))\rfloor=D$.

**Linear obstruction.** For $d=D$ and $p=1/M$, the mean is $17/4$ and (2) gives $1/(16M)$. Thus

$$
\frac{3}{16}\le\operatorname{Var}Z\le
\frac{(D-2)^2}{8(D-1)M}<\frac{D}{8M}=\frac{17}{128}<\frac{3}{16}.
$$

This contradiction proves the theorem. The first instance is $k=5$, $n=61$, $D=34$. $\square$

## Why four is the threshold

**Corollary.** For $k\ge1$, there is some $n\ge k$ with unequal optima if and only if $k\ge4$.

Theorems 1 and 2 prove sufficiency. For necessity take $1\le k\le3$ and a positive integer cutoff $d$. Put $M=2^k$. Attainment in either direction requires $L\ge\lceil2d(M-1)/M\rceil$ by pair counting or (2) at $p=1/M$. For $2d<L$ the bound is automatic. For odd $d$, apply the bound at $(L+1,d+1)$ by appending a parity bit to every codeword or doubling the array as on page 2.

Together these inequalities give $L\ge\sum_{i=0}^{k-1}\lceil d/2^i\rceil$. To see this, write $d=4q+r$ with $1\le r\le4$. Each increment of $q$ adds $4,6,7$ for $k=1,2,3$ respectively. At $q=0$ the bounds for increasing $r$ are $(1,2,3,4)$, $(2,3,5,6)$ and $(3,4,6,7)$.

For $k=3$ use, in order, the identity, the identity with a parity column, the seven nonzero columns with one deleted, and all seven. The last set gives weight four on every nonzero row combination. For $k=2$ use the identity for distance one and all three nonzero columns for distance two, adding copies of the latter for each increase by two. For $k=1$ repeat the input bit. This also constructs the increments in $q$ (see [4, §§V–VI]). Row reduction and permutation give $[I_k\mid P]$. The two maps with matrices $P^\top$ and $P$ attain the cutoff. Zero columns pad any excess length. $\square$

## Two further consequences

**Array size.** For $(L,d)=(19,10)$, (2) implies $p\ge1/20$. Equality is impossible because $2^{19}p$ is an integer. For $p<3/40$, (1) gives

$$
(40p-2)(3-40p)\le (160/19)p(20p-1).
$$

Cancel $20p-1>0$ to get $p\ge19/280$, which also holds for $p\ge3/40$. By the doubling argument this bound holds at length 18 and strength 8 as well. For strength 8 or 9 respectively, the index (rows per pattern) is an integer $1024p\ge70$. Thus at least 17,920 rows are needed at length 18 and at least 35,840 at length 19.

**Five output bits.** Dropping an output preserves any lower bound on LBN, so Theorem 1 gives upper bounds 8 and 9 for $\operatorname{MLBN}(14,5)$ and $\operatorname{MLBN}(15,5)$. For equality, evaluate the affine forms $c+b\cdot x$ at all 16 four-bit points and append three or four coordinates of $b$. Nonconstant forms have weight 8 before appending. The constant one has weight 16. Evaluations at zero and the four unit vectors determine the form, giving systematic generators with the required distances.

---

## A second check at length 19

The first separation in Theorem 1 can also be checked directly with a cubic polynomial. Suppose an array of length 19 and strength 9 has density $p=1/16$. Retain the adjacency operator $A$ and multiplicity $f$ from page 2. Put $g=(I+A)f$ and let $T_i$ flip bit $i$. For each $i$, $z_i=(I+T_i)g$ is an integer-valued function with mean $5/2$. The pointwise inequality $(z_i-2)(z_i-3)\ge0$ gives $\langle z_i,z_i\rangle\ge13/2$. Also $\langle f,g\rangle\ge\langle f,f\rangle\ge1/16$. Hence

$$
H=\sum_{i=1}^{19}\langle z_i,z_i\rangle+160\langle f,g\rangle
\ \ge\ 19\cdot\frac{13}{2}+10=\frac{267}{2}.
$$

The commuting flips are self-adjoint involutions and $\sum_i T_i=A$. Thus $\sum_i(I+T_i)^2=2(19I+A)$. We get $H=\langle f,P(A)f\rangle$, where

$$
P(u)=2(u+1)^2(u+19)+160(u+1)=2(u+1)(u+9)(u+11).
$$

Strength 9 leaves nonconstant eigenvalues only among $-1,-3,\ldots,-19$. On this list $P$ is nonpositive. Its only positive interval below $-1$ lies strictly between the adjacent values $-11$ and $-9$. The constant projection of $f$ equals $p$, so

$$
H\le P(19)p^2=\frac{33\,600}{256}=\frac{525}{4}<\frac{267}{2}.
$$

This contradiction uses the same integer constraint as the variance proof. It rules out the $19$-column array. The doubling argument on page 2 then excludes the $18$-column array with $16\,384$ rows and strength eight, hence every map from fourteen bits to four with linear branch number at least nine.

## Formal verification and scope

The [Lean 4.29.0 project](https://github.com/saiarung27/branch-number-separation) proves both theorems, the threshold, inequality (1), the size bounds and the two five-output optima. It checks the 32-word seed at $k=5$ directly. For each later step replace a codeword $c$ by $(b,c,b,c\oplus b\mathbf1)$ for $b=0,1$. With equal new bits distances double. With opposite bits the two blocks contribute $L$ in total, plus two for the new bits. The new distance is $2D$ in either case. The systematic coordinates remain visible. This gives an alternative to the tensor construction. Python checks the Paley seed, finite witnesses, edge multipliers and cubic arithmetic.

## References and disclosure

[1] A. Canteaut and S. Rasoolzadeh. [Vectorial Boolean Functions with High Linear and Differential Branch Numbers](https://opencryptology.org/2026/3157.pdf#page=13). IACR ePrint 2026/3157, Table 1 and Open Problem 1.

[2] S. A. Gunuganti. [Systematic codes below the Griesmer bound at distance 9 and 10](https://github.com/saiarung27/branch-number-4/blob/main/Branch/Hadamard.lean). 2026. [Archived note](https://doi.org/10.5281/zenodo.25254940).

[3] D. S. Krotov, F. Özbudak and V. N. Potapov. [Generalizing the Bierbrauer-Friedman bound for orthogonal arrays](https://arxiv.org/abs/2411.16559). 2025.

[4] E. Guerrini, A. Meneghetti and M. Sala. [On optimal nonlinear systematic codes](https://arxiv.org/pdf/1506.03227#page=15). 2016.

[5] [Paley type II construction](https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/matrices/hadamard_matrix.html#sage.combinat.matrices.hadamard_matrix.hadamard_matrix_paleyII). SageMath reference manual, Hadamard matrices.

Claude suggested the problem. OpenAI Codex developed the proof, formalization, checks and exposition with Sai Arun Gunuganti. This preprint invites human review. Priority remains unconfirmed.
