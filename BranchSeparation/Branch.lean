module

public import BranchSeparation.Arrays

/-! Branch numbers in the reversed dimensions of Canteaut and Rasoolzadeh.
A map is completely unrestricted. The linear branch number is tested on
every nontrivial input/output mask, including masks whose input part is zero. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {k n m : Nat}

def join : {n : Nat} → Word n → Word k → Word (k+n)
  | 0, _, y => y
  | _+1, x, y => put (x 0) (join (rest x) y)

theorem split_word (s : Word (k+n)) :
    ∃ x : Word n, ∃ y : Word k, s = join x y := by
  induction n with
  | zero => exact ⟨nilW, s, rfl⟩
  | succ n ih =>
    obtain ⟨x, y, h⟩ := ih (rest s)
    refine ⟨put (s 0) x, y, ?_⟩
    rw [join, rest_put, put_z, ←h, put_rest]

theorem wt_join (x : Word n) (y : Word k) : wt (join x y) = wt x + wt y := by
  induction n with
  | zero => rw [join, show wt x = 0 by rfl, Int.zero_add]
  | succ n ih =>
    rw [join, wt_put, ih]
    have e := wt_put (x 0) (rest x)
    rw [put_rest] at e; rw [e]; grind

theorem chi_join (s x : Word n) (t y : Word k) :
    chi (join s t) (join x y) = chi s x * chi t y := by
  induction n with
  | zero => simp only [join, chi, Int.one_mul]
  | succ n ih =>
    simp only [join, ih, chi, put_z, rest_put]; grind

theorem dist_join (s x : Word n) (t y : Word k) :
    dist (join s t) (join x y) = dist s x + dist t y := by
  induction n with
  | zero => rw [join, join, show dist s x = 0 by rfl, Int.zero_add]
  | succ n ih =>
    have e := dist_put (s 0) (x 0) (rest s) (rest x)
    rw [put_rest, put_rest] at e
    simp only [join, dist_put, ih, e]; grind

def DB (F : Word k → Word n) (d : Int) : Prop :=
  ∀ x y, x ≠ y → d ≤ dist x y + dist (F x) (F y)

def LB (G : Word n → Word k) (d : Int) : Prop :=
  ∀ (a : Word n) (b : Word k), 0 < wt a + wt b → wt a + wt b < d →
    total (cube n) (fun x => chi a x * chi b (G x)) = 0

def OptD (k n : Nat) (d : Int) : Prop :=
  (∃ F : Word k → Word n, DB F d) ∧ ∀ F : Word k → Word n, ¬DB F (d+1)
def OptL (n k : Nat) (d : Int) : Prop :=
  (∃ G : Word n → Word k, LB G d) ∧ ∀ G : Word n → Word k, ¬LB G (d+1)

def graph (F : Word n → Word k) (x : Word n) : Word (k+n) := join x (F x)
theorem to_array {G : Word n → Word k} {d : Int} (h : LB G d) :
    Vanishes (rows (graph G)) d := by
  intro s hp hl
  obtain ⟨a,b,rfl⟩ := split_word s
  rw [wt_join] at hp hl
  rw [rows_walsh]
  simp only [graph, chi_join]
  exact h a b hp hl

theorem lin14 (G : Word 14 → Word 4) : ¬ LB G 9 :=
  fun h => no18 _ (rows_nn (graph G)) (rows_size _) (to_array h)
theorem lin15 (G : Word 15 → Word 4) : ¬ LB G 10 :=
  fun h => no19 _ (rows_nn (graph G)) (rows_size _) (to_array h)
theorem lin29 (G : Word 29 → Word 4) : ¬ LB G 17 :=
  fun h => no33 _ (rows_nn (graph G)) (rows_size _) (to_array h)
theorem lin30 (G : Word 30 → Word 4) : ¬ LB G 18 :=
  fun h => no34 _ (rows_nn (graph G)) (rows_size _) (to_array h)

/-- A single column contributes at most M^2/2 to the ordered pair sum. -/
theorem one_column (v : Word k → Bool) :
    2*total (cube k) (fun x => total (cube k) (fun y => if v x = v y then 0 else 1)) ≤
      (2:Int)^k * 2^k := by
  have e (x y : Word k) :
      2*(if v x = v y then (0:Int) else 1) = 1 - sign (v x) * sign (v y) := by
    cases v x <;> cases v y <;> decide
  rw [←tmul]
  simp only [← tmul (cube k) 2, e, tsub, cconst, tmul, tmulR]
  have := sq (total (cube k) (fun x => sign (v x)))
  grind

theorem pair_sum (R : Word k → Word m) :
    2*total (cube k) (fun x => total (cube k) (fun y => dist (R x) (R y))) ≤
      (m:Int)*((2:Int)^k * 2^k) := by
  let q (x y : Word k) (i : Fin m) : Int := if R x i = R y i then 0 else 1
  have h := tle (l := idx m) (fun i => one_column (fun x => R x i))
  rw [iconst, tmul] at h
  have e (x : Word k) := swap (cube k) (idx m) (q x)
  unfold dist
  change 2*total (cube k) (fun x => total (cube k) (fun y => total (idx m) (q x y))) ≤ _
  simp only [e]
  rw [swap (cube k) (idx m) (fun x i => total (cube k) (fun y => q x y i))]
  exact h

theorem pow2pos (n : Nat) : 0 < (2:Int)^n := Int.pow_pos (by decide)

/-- Integer Plotkin bound for a map with k input bits. -/
theorem db_bound {F : Word k → Word n} {d : Int} (h : DB F d) :
    2*d*((2:Int)^k-1) ≤ (n+k : Int)*2^k := by
  classical
  have row (x : Word k) : d*((2:Int)^k-1) ≤
      total (cube k) (fun y => dist (graph F x) (graph F y)) := by
    have p (y : Word k) : d - (if x = y then d else 0) ≤
        dist (graph F x) (graph F y) := by
      split
      · rename_i e; rw [e, dist_self]; omega
      · rename_i ne; rw [Int.sub_zero, graph, graph, dist_join]; exact h x y ne
    have t := tle (l := cube k) p
    rw [tsub, cconst, delta x (fun _ => d)] at t
    apply Int.le_trans _ t; grind
  have t := tle (l := cube k) row
  rw [cconst] at t
  have b := Int.le_trans (Int.mul_le_mul_of_nonneg_left t (by decide : (0:Int) ≤ 2))
    (pair_sum (graph F))
  rw [Int.natCast_add] at b
  apply Int.le_of_mul_le_mul_left _ (pow2pos k)
  grind
end Branch
