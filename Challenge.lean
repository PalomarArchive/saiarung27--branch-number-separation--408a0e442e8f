module

/-!
# A separation of linear and differential branch numbers

This file states the results. It imports nothing beyond Lean core and contains
no proofs. `Solution.lean` supplies them.

For a map `F` from `k` bits to `n` bits, the *differential branch number* is the
least value of `wt a + wt b` over nonzero input differences `a` and the output
differences `b` that `a` can produce. For a map `G` from `n` bits to `k` bits, the
*linear branch number* is the least value of `wt a + wt b` over the mask pairs
`(a, b)`, not both zero, whose Walsh coefficient is nonzero. Each is maximized
over **all** maps, linear or not. Open Problem 1 of A. Canteaut and
S. Rasoolzadeh, *Vectorial Boolean Functions with High Linear and Differential
Branch Numbers* (IACR ePrint 2026/3157, version of 4 December 2026,
<https://eprint.iacr.org/2026/3157>), asks for positive integers `m ≤ n` such that
the linear maximum from `n` to `m` bits differs from the differential maximum from
`m` to `n` bits. Their `m` is called `k` here. Branch numbers measure how well an
S-box resists linear and differential attacks in ciphers whose diffusion layer
only permutes bits.

The results are

* `openProblem1`, `theorem1`: the maxima can differ, with exact values at
  `k = 4` and `n = 14, 15, 29, 30`,
* `theorem2`: a separation for every `k ≥ 5`,
* `threshold`: for positive `k`, some `n ≥ k` separates them exactly when `k ≥ 4`,
* `five14`, `five15`: the exact linear maxima from 14 and 15 bits to 5 bits, which
  Table 1 of the same paper leaves between two values,
* `variance`, `size18`, `size19`: bounds for binary orthogonal arrays. The upper
  bounds on linear branch numbers for `k ≥ 4` come from the same edge argument,
* `cube_complete`, `chi_parity`, `db_differential`: the definitions below agree
  with the usual ones.

All sums are unnormalized integers. Weights and distances are integers too, so a
cutoff `d` may be any integer. A map *attains* `d` if its branch number is at least
`d`. A map that attains `d` also attains every smaller cutoff.

The exact linear optimum in `theorem2` is left open, as is the question of whether
the array bounds are attained. The author has not established priority.
-/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {α : Type} {k n : Nat}

/-! ## Words, weight and distance -/

/-- The sum of `f` over a list, with repetitions. -/
def total (l : List α) (f : α → Int) : Int := (l.map f).sum

/-- A binary word of length `n`. -/
abbrev Word (n : Nat) := Fin n → Bool
/-- The empty word. -/
def nilW : Word 0 := fun _ => false
/-- Put the bit `b` in front of a word. -/
def put (b : Bool) (x : Word n) : Word (n+1) := Fin.cases b x
/-- Remove the first bit of a word. -/
def rest (x : Word (n+1)) : Word n := fun i => x i.succ
/-- The all-zero word. -/
def zero (n : Nat) : Word n := fun _ => false
/-- The bitwise sum modulo two. -/
def xorW (x y : Word n) : Word n := fun i => x i ^^ y i
/-- The bitwise product. It keeps the bits of `x` at the positions where `s` is one
and replaces the others by zero. -/
def project (s x : Word n) : Word n := fun i => s i && x i

/-- A list of all words of length `n`. See `cube_complete`. -/
def cube : (n : Nat) → List (Word n)
  | 0 => [nilW]
  | n+1 => (cube n).map (put false) ++ (cube n).map (put true)

/-- The positions `0, ..., n-1`. -/
abbrev idx (n : Nat) := List.finRange n
/-- A bit as an integer. -/
def bit (a : Bool) : Int := if a then 1 else 0
/-- The Hamming weight. -/
def wt (x : Word n) := total (idx n) (fun i => bit (x i))
/-- The Hamming distance. -/
def dist (x y : Word n) := total (idx n) (fun i => if x i = y i then 0 else 1)

/-- The sign `(-1)^b`. -/
def sign (b : Bool) : Int := if b then -1 else 1
/-- The character `(-1)^(s·x)`, where `s·x` is the inner product modulo two.
See `chi_parity`. -/
def chi : {n : Nat} → Word n → Word n → Int
  | 0, _, _ => 1
  | _+1, s, x => sign (s 0 && x 0) * chi (rest s) (rest x)

/-! ## Branch numbers -/

/-- The differential branch number of `F` is at least `d`. The word `(x, F x)` is
at distance at least `d` from every other word of this form. `db_differential`
gives the same condition in terms of differentials. -/
def DB (F : Word k → Word n) (d : Int) : Prop :=
  ∀ x y, x ≠ y → d ≤ dist x y + dist (F x) (F y)

/-- The linear branch number of `G` is at least `d`. Every Walsh coefficient at a
mask pair of total weight strictly between `0` and `d` is zero. A pair with `a = 0`
and `b ≠ 0` is tested too. `G` is an arbitrary map. -/
def LB (G : Word n → Word k) (d : Int) : Prop :=
  ∀ (a : Word n) (b : Word k), 0 < wt a + wt b → wt a + wt b < d →
    total (cube n) (fun x => chi a x * chi b (G x)) = 0

/-- The maximum differential branch number over all maps from `k` bits to `n`
bits is `d`: some map attains `d` and no map attains `d+1`. -/
def OptD (k n : Nat) (d : Int) : Prop :=
  (∃ F : Word k → Word n, DB F d) ∧ ∀ F : Word k → Word n, ¬DB F (d+1)
/-- The maximum linear branch number over all maps from `n` bits to `k` bits is
`d`: some map attains `d` and no map attains `d+1`. -/
def OptL (n k : Nat) (d : Int) : Prop :=
  (∃ G : Word n → Word k, LB G d) ∧ ∀ G : Word n → Word k, ¬LB G (d+1)

/-- Some cutoff `d` is attained by the differential branch number of a map from
`k` bits to `n` bits, but by the linear branch number of no map from `n` bits to
`k` bits. The differential maximum is then strictly larger. -/
def Gap (k n : Nat) :=
  ∃ d : Int, (∃ F : Word k → Word n, DB F d) ∧ ∀ G : Word n → Word k, ¬ LB G d

/-- The two maxima agree: each integer cutoff is attained on both sides or on
neither. -/
def Same (k n : Nat) : Prop := ∀ d : Int,
    (∃ F : Word k → Word n, DB F d) ↔ (∃ G : Word n → Word k, LB G d)

/-- The larger dimension used in `theorem2`, given by `large r = 68 * 2^r - 7 - r`.
The closed form is part of that theorem. -/
def large : Nat → Nat
  | 0 => 61
  | r+1 => large r + (5+r) + 1 + large r

/-! ## Orthogonal arrays -/

open scoped Classical in
/-- An array of words is given by a function `f` that counts how often each word
occurs as a row. `fiber f s y` is the number of rows, with multiplicity, that agree
with `y` on the positions in `s`, for a word `y` that is zero outside `s`. For any
other `y` it is zero. `ArrayOfStrength` uses it only at words `project s x`, which
are zero outside `s`. -/
noncomputable def fiber (f : Word n → Int) (s y : Word n) :=
  total (cube n) (fun x => if project s x = y then f x else 0)

/-- `f` is a nonempty binary orthogonal array of strength `t`, with repeated rows
allowed. For every set of at most `t` positions, all patterns on these positions
occur equally often. -/
def ArrayOfStrength (f : Word n → Int) (t : Int) :=
  (∀ x, 0 ≤ f x) ∧ 0 < total (cube n) f ∧
  ∀ s, wt s ≤ t → ∀ x y, fiber f s (project s x) = fiber f s (project s y)

/-! ## The definitions agree with the usual ones -/

/-- The list `cube n` contains every word of length `n` exactly once. -/
theorem cube_complete (n : Nat) : (cube n).Nodup ∧ ∀ x : Word n, x ∈ cube n := sorry

/-- `chi s x` is `1` if `s` and `x` have an even number of common ones, and `-1`
otherwise. -/
theorem chi_parity (s x : Word n) :
    chi s x = if wt (project s x) % 2 = 0 then 1 else -1 := sorry

/-- `DB F d` says that `wt a + wt b` is at least `d` whenever the nonzero input
difference `a` produces the output difference `b` for some input `x`. -/
theorem db_differential (F : Word k → Word n) (d : Int) :
    DB F d ↔ ∀ (a : Word k) (b : Word n), a ≠ zero k →
      (∃ x, xorW (F x) (F (xorW x a)) = b) → d ≤ wt a + wt b := sorry

/-! ## Results on branch numbers -/

/-- **An affirmative answer to Open Problem 1.** There are positive dimensions
`k ≤ n` for which the maximum differential branch number from `k` to `n` bits is
strictly larger than the maximum linear branch number from `n` to `k` bits. -/
theorem openProblem1 : ∃ k n : Nat, 0 < k ∧ k ≤ n ∧ Gap k n := sorry

/-- **Exact values for `k = 4`.** For `n = 14, 15, 29, 30` the differential maxima
from 4 to `n` bits are `9, 10, 17, 18`. The linear maxima from `n` to 4 bits are
`8, 9, 16, 17`. -/
theorem theorem1 :
    (OptD 4 14 9 ∧ OptL 14 4 8) ∧ (OptD 4 15 10 ∧ OptL 15 4 9) ∧
    (OptD 4 29 17 ∧ OptL 29 4 16) ∧ (OptD 4 30 18 ∧ OptL 30 4 17) := sorry

/-- **A separation for every `k ≥ 5`.** Write `k = 5+r`, `M = 2^k` and
`D = 17M/16 = 34 * 2^r`. Take `n = large r`, so that `n + k + 2 = 2D`. The
differential maximum is exactly `D`, and no map from `n` to `k` bits has linear
branch number at least `D`. The exact linear maximum is not determined. -/
theorem theorem2 (r : Nat) :
    5+r ≤ large r ∧ (large r:Int) + ((5+r:Nat):Int)+2 = 68*(2:Int)^r ∧
    OptD (5+r) (large r) (34*(2:Int)^r) ∧
    ∀ G : Word (large r) → Word (5+r), ¬LB G (34*(2:Int)^r) := sorry

/-- **The threshold.** For positive `k`, the two maxima differ for at least one
`n ≥ k` if and only if `k ≥ 4`. This does not say that they differ for every
larger `n`. -/
theorem threshold (k : Nat) (hk : 0 < k) :
    (∃ n, k ≤ n ∧ ¬ Same k n) ↔ 4 ≤ k := sorry

/-- The maximum linear branch number from 14 to 5 bits is 8. Table 1 of Canteaut and
Rasoolzadeh gives the range 8 to 9 for this pair of dimensions. -/
theorem five14 : OptL 14 5 8 := sorry
/-- The maximum linear branch number from 15 to 5 bits is 9. Table 1 of Canteaut and
Rasoolzadeh gives the range 9 to 10 for this pair of dimensions. -/
theorem five15 : OptL 15 5 9 := sorry

/-! ## Results on orthogonal arrays -/

/-- **The edge-variance inequality.** Let `f` be an array of length `n`, strength
`d-1` and `T` rows, with `n ≤ 2d`. Put `Q = 2^n` and let `r` be the remainder of
`4dT` modulo `Q`. The inequality compares two bounds for the variance of a row
count near a random edge of the cube, multiplied by `n * Q^2`. Both divisions in
the statement round down, and `Q` is positive. The case `d > n` is allowed. -/
theorem variance {n : Nat} (f : Word n → Int) (d : Int)
    (hs : ArrayOfStrength f (d-1)) (hd : (n:Int) ≤ 2*d) :
    let Q := (2:Int)^n
    let T := total (cube n) f
    let a := (4*d*T)/Q
    let r := 4*d*T-a*Q
    (n:Int)*r*(Q-r) ≤
      8*(((n:Int)-d)*((n:Int)-d)/4)*(2*d*T*T-(2*d-n)*T*Q) := sorry

/-- A binary orthogonal array of length 18 and strength 8 has at least 17920 rows,
counted with multiplicity. Attainment is not claimed. -/
theorem size18 (f : Word 18 → Int) (h : ArrayOfStrength f 8) :
    17920 ≤ total (cube 18) f := sorry

/-- A binary orthogonal array of length 19 and strength 9 has at least 35840 rows,
counted with multiplicity. Attainment is not claimed. -/
theorem size19 (f : Word 19 → Int) (h : ArrayOfStrength f 9) :
    35840 ≤ total (cube 19) f := sorry
end Branch
