module

public import BranchSeparation.Linear

/-! Concrete optimal values, checked by reduction in the Lean kernel. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

@[expose] public section

namespace Branch
variable {k n : Nat}

theorem member (x : Word n) : x ∈ cube n := by
  induction n with
  | zero => simp [cube, nil_eq x]
  | succ n ih =>
    rw [cube, List.mem_append]
    have e := put_rest x
    cases h : x 0
    · left; exact List.mem_map.mpr ⟨rest x, ih _, h ▸ e⟩
    · right; exact List.mem_map.mpr ⟨rest x, ih _, h ▸ e⟩

def bits (n a : Nat) : Word n := fun i => a.testBit i.val
def value : {n : Nat} → Word n → Nat
  | 0, _ => 0
  | _+1, x => (x 0).toNat + 2*value (rest x)
def mat (k n : Nat) (cols : List Nat) : Mat k n := fun i => bits k (cols[i.val]?.getD 0)

theorem checked {A : Mat k n} {d : Int}
    (h : ∀ b ∈ cube k, 0 < wt b → d ≤ wt b + wt (mask A b)) :
    Good A d := fun b hb => h b (member _) (wt_pos b hb)

theorem checkD {F : Word k → Word n} {d : Int}
    (h : ∀ x ∈ cube k, ∀ y ∈ cube k, 0 < dist x y → d ≤ dist x y + dist (F x) (F y)) :
    DB F d := by
  intro x y ne
  apply h x (member x) y (member y)
  rw [←wt_xor]; exact wt_pos _ (xor_ne_zero ne)

/-- S. A. Gunuganti, doi:10.5281/zenodo.25254940, Branch/Hadamard.lean.
The four low bits index the rows. -/
def table : List Nat :=
  [358832,193377,386754,199411,71188,249221,398822,317527,
   179416,361849,498442,420907,443068,273357,221534,110767]
def witness (n : Nat) (x : Word 4) : Word n := bits n ((table[value x]?.getD 0) / 16)
def cols4 : List Nat := [3,5,6,7,9,10,11,12,13,14,15,1,2,4,8]
def simplex4 : Mat 4 15 := mat 4 15 cols4

theorem d14 : DB (witness 14) 9 := by apply checkD; decide +kernel
theorem d15 : DB (witness 15) 10 := by apply checkD; decide +kernel
theorem simplex4_distance (x y : Word 4) (ne : x ≠ y) :
    dist (mask simplex4 x) (mask simplex4 y) = 8 := by
  have e : ∀ b ∈ cube 4, 0 < wt b → wt (mask simplex4 b) = 8 := by decide +kernel
  have t := e _ (member _) (wt_pos _ (xor_ne_zero ne))
  rw [mask_xor, wt_xor] at t
  exact t

theorem d_extend {F : Word 4 → Word n} {d : Int} (h : DB F d) :
    DB (fun x => join (F x) (mask simplex4 x)) (d+8) := by
  intro x y he
  rw [dist_join, simplex4_distance _ _ he]; have := h x y he; omega

theorem l14 : Good (mat 4 14 cols4) 8 := by apply checked; decide +kernel
theorem l15 : Good (mat 4 15 cols4) 9 := by apply checked; decide +kernel
theorem l29 : Good (mat 4 29 (cols4 ++ cols4)) 16 := by apply checked; decide +kernel
theorem l30 : Good (mat 4 30 (cols4 ++ cols4)) 17 := by apply checked; decide +kernel

theorem D14 : OptD 4 14 9 := by
  refine ⟨⟨_, d14⟩, fun F h => ?_⟩
  have q := db_bound h; revert q; decide
theorem D15 : OptD 4 15 10 := by
  refine ⟨⟨_, d15⟩, fun F h => ?_⟩
  have q := db_bound h; revert q; decide
theorem D29 : OptD 4 29 17 := by
  refine ⟨⟨_, d_extend d14⟩, fun F h => ?_⟩
  have q := db_bound h; revert q; decide
theorem D30 : OptD 4 30 18 := by
  refine ⟨⟨_, d_extend d15⟩, fun F h => ?_⟩
  have q := db_bound h; revert q; decide

theorem L14 : OptL 14 4 8 := ⟨⟨_, good_lb l14⟩, lin14⟩
theorem L15 : OptL 15 4 9 := ⟨⟨_, good_lb l15⟩, lin15⟩
theorem L29 : OptL 29 4 16 := ⟨⟨_, good_lb l29⟩, lin29⟩
theorem L30 : OptL 30 4 17 := ⟨⟨_, good_lb l30⟩, lin30⟩

theorem theorem1 :
    (OptD 4 14 9 ∧ OptL 14 4 8) ∧ (OptD 4 15 10 ∧ OptL 15 4 9) ∧
    (OptD 4 29 17 ∧ OptL 29 4 16) ∧ (OptD 4 30 18 ∧ OptL 30 4 17) :=
  ⟨⟨D14,L14⟩, ⟨D15,L15⟩, ⟨D29,L29⟩, ⟨D30,L30⟩⟩

/-- A separation witnessed at a single integral cutoff. -/
def Gap (k n : Nat) :=
  ∃ d : Int, (∃ F : Word k → Word n, DB F d) ∧ ∀ G : Word n → Word k, ¬ LB G d

/-- An affirmative answer to Open Problem 1. -/
theorem openProblem1 : ∃ k n : Nat, 0 < k ∧ k ≤ n ∧ Gap k n :=
  ⟨4,14,by decide,by decide,9,⟨_, d14⟩,lin14⟩
end Branch
