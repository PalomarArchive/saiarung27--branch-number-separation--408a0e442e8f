module

public import BranchSeparation.Small

/-! Projections, the index bound, and two linear optima with five output bits. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {n k : Nat}

def project (s x : Word n) : Word n := fun i => s i && x i
open scoped Classical in
noncomputable def fiber (f : Word n → Int) (s y : Word n) :=
  total (cube n) (fun x => if project s x = y then f x else 0)

/-- Uniform projections onto every subset of at most t positions. Coordinates
outside the subset are zero-filled. The rows can have repetitions. -/
def ArrayOfStrength (f : Word n → Int) (t : Int) :=
  (∀ x, 0 ≤ f x) ∧ 0 < total (cube n) f ∧
  ∀ s, wt s ≤ t → ∀ x y, fiber f s (project s x) = fiber f s (project s y)

theorem chi_project (s x : Word n) : chi s (project s x) = chi s x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : rest (project s x) = project (rest s) (rest x) := rfl
    have q : (s 0 && (project s x) 0) = (s 0 && x 0) := by simp [project]
    simp only [chi, q, e, ih]

theorem project_flip (s y : Word n) (i : Fin n) (hi : s i = true) :
    project s (flip i y) = flip i (project s y) := by
  funext j; by_cases e : i = j
  · subst j; simp [project, flip, hi]
  · simp [project, flip, e]

theorem uniform_vanish {f : Word n → Int} {t : Int} (h : ArrayOfStrength f t) :
    Vanishes f (t+1) := by
  classical
  intro s hp hl
  obtain ⟨i,hi⟩ : ∃ i, s i = true := by
    apply Classical.byContradiction; intro no
    have e : s = zero n := by
      funext j
      have hh : s j ≠ true := fun e => no ⟨j,e⟩
      simp [zero, Bool.eq_false_iff.mpr hh]
    rw [e, wt_zero] at hp; omega
  have inv (y : Word n) : fiber f s (flip i y) = fiber f s y := by
    by_cases hy : project s y = y
    · have e := h.2.2 s (by omega) (flip i y) y
      rwa [project_flip s y i hi,hy] at e
    · have out (x : Word n) : project s x ≠ y := by
        intro e; apply hy; rw [←e]; funext j; simp [project]
      have out' (x : Word n) : project s x ≠ flip i y := by
        intro e; apply out (flip i x); rw [project_flip s x i hi,e,flip_twice]
      simp [fiber, out, out']
  have hz : walsh (fiber f s) s = 0 := by
    have q := walsh_flip (fiber f s) s i
    rw [show (fun x => fiber f s (flip i x)) = fiber f s from funext inv,
      hi, show sign true = -1 from rfl] at q
    omega
  unfold walsh fiber at hz
  simp only [←tmul] at hz
  rw [swap (cube n) (cube n)
    (fun y x => chi s y * (if project s x = y then f x else 0))] at hz
  refine Eq.trans ?_ hz
  apply tc; intro x
  have e := delta (project s x) (fun y => chi s y * f x)
  rw [chi_project] at e
  refine Eq.trans e.symm ?_
  apply tc; intro y; split <;> simp

/-- Successive restrictions force the number of rows to be divisible by 2^t. -/
theorem divisible (t : Nat) (ht : t ≤ n) (f : Word n → Int)
    (h : Vanishes f (t+1)) : (2:Int)^t ∣ total (cube n) f := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      let f0 := fun x : Word n => f (put false x)
      let f1 := fun x : Word n => f (put true x)
      have r (s : Word n) (hl : wt s < (t:Int)+1) :
          walsh f0 s - walsh f1 s = 0 := by
        have e := h (put true s)
          (by rw [wt_put]; have := wt_nn s; change 0 < 1+wt s; omega)
          (by rw [wt_put]; change 1+wt s < _; omega)
        rw [walsh_put, show sign true = -1 from rfl] at e
        unfold f0 f1; omega
      have h0 : Vanishes f0 (t+1) := by
        intro s hp hl
        have a := h (put false s) (by simpa [bit] using hp)
          (by rw [wt_put]; change 0+wt s < _; omega)
        rw [walsh_put, show sign false = 1 from rfl] at a
        have b := r s hl
        unfold f0 f1 at *; omega
      obtain ⟨u, hu⟩ := ih (by omega : t ≤ n) f0 h0
      have b := r (zero n) (by rw [wt_zero]; omega)
      rw [walsh_zero, walsh_zero] at b
      refine ⟨u, ?_⟩
      rw [cs, Int.pow_succ]
      change total (cube n) f0 + total (cube n) f1 = _
      grind

theorem index19 (f : Word 19 → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : 0 < total (cube 19) f) (hv : Vanishes f 10) :
    35840 ≤ total (cube 19) f := by
  have u := first_moment _ 10 hn hv (by decide)
  have v := edge_bound f 10 160 2 _ hn rfl hv (by decide) (by decide) cap_19
  obtain ⟨j, ej⟩ := divisible 9 (by decide : 9 ≤ 19) f hv
  let T := total (cube 19) f
  have e : (2:Int)^19 = 524288 := by decide
  rw [e] at u v
  have p : 524288 ≤ 20*T := by
    apply Int.le_of_mul_le_mul_left _ ht
    unfold T; grind
  have strict : 0 < 20*T-524288 := by omega
  have q : (20*T-524288)*(19*524288) ≤ (20*T-524288)*(280*T) := by
    unfold T; grind
  have z := Int.le_of_mul_le_mul_left q strict
  omega

theorem size19 (f : Word 19 → Int) (h : ArrayOfStrength f 9) :
    35840 ≤ total (cube 19) f := index19 f h.1 h.2.1 (uniform_vanish h)

theorem size18 (f : Word 18 → Int) (h : ArrayOfStrength f 8) :
    17920 ≤ total (cube 18) f := by
  have b := index19 (doubled f)
    (by intro x; unfold doubled; split <;> apply h.1)
    (by rw [double_count]; have := h.2.1; omega)
    (double_vanish _ 10 (by decide) (uniform_vanish h))
  rw [double_count] at b
  omega

theorem lb_rest {G : Word n → Word (k+1)} {d : Int} (h : LB G d) :
    LB (fun x => rest (G x)) d := by
  intro a b hp hl
  have e := h a (put false b) (by simpa [bit] using hp) (by simpa [bit] using hl)
  have q (x : Word n) : chi (put false b) (G x) = chi b (rest (G x)) := by
    rw [chi, put_z, rest_put]; simp [sign]
  simpa only [q] using e

def cols5 : List Nat := [7,11,13,14,19,21,22,25,26,28,31,3,5,9,17]
theorem five14 : OptL 14 5 8 := by
  have g : Good (mat 5 14 cols5) 8 := by apply checked; decide +kernel
  exact ⟨⟨_,good_lb g⟩,fun G h => lin14 _ (lb_rest h)⟩
theorem five15 : OptL 15 5 9 := by
  have g : Good (mat 5 15 cols5) 9 := by apply checked; decide +kernel
  exact ⟨⟨_,good_lb g⟩,fun G h => lin15 _ (lb_rest h)⟩
end Branch
