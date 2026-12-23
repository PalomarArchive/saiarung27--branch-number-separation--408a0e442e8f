module

public import BranchSeparation.Family

/-! Sharpness of the threshold. Both one-sided existence statements are
equivalent at every cutoff in the first three smaller dimensions. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {k n : Nat} {d : Int}

def Basic (k n : Nat) (d : Int) :=
  2*d*((2:Int)^k-1) ≤ ((n:Int)+k)*2^k
def Bounds (k n : Nat) (d : Int) :=
  Basic k n d ∧ (d%2=1 → Basic k (n+1) (d+1))

theorem first_moment (f : Word n → Int) (d : Int) (hn : ∀ x, 0 ≤ f x)
    (hv : Vanishes f d) (hl : (n:Int) ≤ 2*d) :
    (2:Int)^n*((2*d-n)*total (cube n) f) ≤ 2*d*total (cube n) f*total (cube n) f := by
  classical
  let g := neighborhood d f
  have step (s : Word n) :
      walsh f s * walsh g s ≤
      if zero n = s then walsh f s * walsh g s else 0 := by
    split
    · exact Int.le_refl _
    · rename_i hs
      unfold g
      rw [wh_neighborhood]
      by_cases h : wt s < d
      · rw [hv _ (wt_pos s (Ne.symm hs)) h]; simp
      · have := Int.mul_nonneg (show 0 ≤ wt s-d by omega) (sq (walsh f s))
        grind
  have h := tle (l := cube n) step
  rw [delta (zero n) (fun s => walsh f s * walsh g s), parseval] at h
  have q (x : Word n) : (2*d-n)*f x ≤ f x * g x := by
    have h1 := Int.mul_nonneg (hn x) (show 0 ≤ adj f x from tnn (fun i => hn (flip i x)))
    have h2 := Int.mul_nonneg (show 0 ≤ 2*d-n by omega) (consecutive (f x))
    unfold g neighborhood; grind
  have z := tle (l := cube n) q
  rw [tmul] at z
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left z (Int.pow_nonneg (by decide))) ?_
  apply Int.le_trans h
  unfold g; rw [walsh_zero, walsh_zero, sum_neighborhood]; grind

theorem array_basic (f : Word (k+n) → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : total (cube (k+n)) f = (2:Int)^n) (hv : Vanishes f d) : Basic k n d := by
  unfold Basic
  by_cases hl : ((k+n:Nat):Int) ≤ 2*d
  · have a := first_moment f d hn hv hl
    rw [ht, Int.pow_add, Int.natCast_add] at a
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (pow2pos n) (pow2pos n))
    grind
  · have p := Int.mul_nonneg (show 0 ≤ (n:Int)+k-2*d by omega)
      (show 0 ≤ (2:Int)^k-1 by have := pow2pos k; omega)
    grind

theorem lb_bounds {G : Word n → Word k} (h : LB G d) : Bounds k n d := by
  have a := to_array h
  refine ⟨array_basic _ (rows_nn _) (rows_size _) a, ?_⟩
  intro odd
  apply array_basic (k := k) (n := n+1) (doubled (rows (graph G)))
  · intro x; unfold doubled; split <;> apply rows_nn
  · change total (cube (k+n+1)) (doubled (rows (graph G))) = _
    rw [double_count, rows_size, Int.pow_succ]; grind
  · apply double_vanish _ (d+1) (by omega)
    rw [Int.add_sub_cancel]; exact a

def parity (x : Word n) : Bool := decide (wt x % 2 = 1)
theorem distance_mod (x y : Word n) : dist x y % 2 = (wt x + wt y) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←put_rest x, ←put_rest y, dist_put, wt_put, wt_put]
    have h := ih (rest x) (rest y)
    cases x 0 <;> cases y 0 <;> simp [bit] <;> omega

theorem db_bounds {F : Word k → Word n} (h : DB F d) : Bounds k n d := by
  refine ⟨db_bound h, fun odd => ?_⟩
  apply db_bound (F := fun x => put (parity (graph F x)) (F x))
  intro x y ne
  have hh := h _ _ ne
  have z := distance_mod (graph F x) (graph F y)
  rw [graph, graph, dist_join] at z
  rw [dist_put]
  unfold graph parity; split
  · rename_i hp
    simp only [decide_eq_decide] at hp
    omega
  · omega

def Available (k n : Nat) (d : Int) := ∃ A : Mat k n, Good A d
theorem weaken {A : Mat k n} {d' : Int} (h : Good A d') (e : d ≤ d') :
    Available k n d := ⟨A, fun b hb => Int.le_trans e (h b hb)⟩

theorem add_simplex {r : Nat} {inc : Int} (B : Mat k r)
    (q : ∀ b ∈ cube k, 0 < wt b → wt (mask B b) = inc)
    (h : Available k n (d-inc)) : Available k (n+r) d := by
  obtain ⟨A, hA⟩ := h
  refine ⟨block B A, fun b hb => ?_⟩
  rw [wt_block, q b (member b) (wt_pos b hb)]
  have := hA b hb; omega

theorem step_bound (h : Bounds k n d) (M : Int) (e : (2:Int)^k=M) :
    2*d*(M-1) ≤ ((n:Int)+k)*M ∧
    (d%2=1 → 2*(d+1)*(M-1) ≤ ((n:Int)+1+k)*M) := by
  unfold Bounds Basic at h
  rw [e, Int.natCast_succ] at h; exact h

theorem small1 (n : Nat) (d : Int) (h : Bounds 1 n d) : Available 1 n d := by
  induction n generalizing d with
  | zero =>
    have q := step_bound h 2 rfl
    apply weaken (A := mat 1 0 []) (d' := 1) (by apply checked; decide +kernel)
    omega
  | succ n ih =>
    apply add_simplex (mat 1 1 [1]) (inc := 1) (by decide +kernel)
    apply ih
    have q := step_bound h 2 rfl
    unfold Bounds Basic; rw [show (2:Int)^1=2 by decide]
    omega

theorem small2 (n : Nat) (d : Int) (h : Bounds 2 n d) : Available 2 n d := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    have q := step_bound h 4 rfl
    by_cases hn : 3 ≤ n
    · obtain ⟨r, er⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
      subst n
      apply add_simplex (mat 2 3 [1,2,3]) (inc := 2) (by decide +kernel)
      apply ih r (by omega)
      unfold Bounds Basic; rw [show (2:Int)^2=4 by decide]; omega
    · match n with
      | 0 => apply weaken (A := mat 2 0 []) (d' := 1) (by apply checked; decide +kernel); omega
      | 1 => apply weaken (A := mat 2 1 [3]) (d' := 2) (by apply checked; decide +kernel); omega
      | 2 => apply weaken (A := mat 2 2 [3,1]) (d' := 2) (by apply checked; decide +kernel); omega
      | _+3 => omega

theorem small3 (n : Nat) (d : Int) (h : Bounds 3 n d) : Available 3 n d := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    have q := step_bound h 8 rfl
    by_cases hn : 7 ≤ n
    · obtain ⟨r, er⟩ : ∃ r, n = r+7 := ⟨n-7,by omega⟩
      subst n
      apply add_simplex (mat 3 7 [1,2,3,4,5,6,7]) (inc := 4) (by decide +kernel)
      apply ih r (by omega)
      unfold Bounds Basic; rw [show (2:Int)^3=8 by decide]; omega
    · match n with
      | 0 => apply weaken (A := mat 3 0 []) (d' := 1) (by apply checked; decide +kernel); omega
      | 1 => apply weaken (A := mat 3 1 [7]) (d' := 2) (by apply checked; decide +kernel); omega
      | 2 => apply weaken (A := mat 3 2 [7,1]) (d' := 2) (by apply checked; decide +kernel); omega
      | 3 => apply weaken (A := mat 3 3 [3,5,6]) (d' := 3) (by apply checked; decide +kernel); omega
      | 4 => apply weaken (A := mat 3 4 [3,5,6,7]) (d' := 4) (by apply checked; decide +kernel); omega
      | 5 => apply weaken (A := mat 3 5 [3,5,6,7,1]) (d' := 4) (by apply checked; decide +kernel); omega
      | 6 => apply weaken (A := mat 3 6 [3,5,6,7,1,2]) (d' := 4) (by apply checked; decide +kernel); omega
      | _+7 => omega

theorem suffices_small (hk : 0 < k) (hl : k < 4) (h : Bounds k n d) :
    Available k n d := by
  match k with
  | 0 => omega
  | 1 => exact small1 n d h
  | 2 => exact small2 n d h
  | 3 => exact small3 n d h
  | _+4 => omega

def Same (k n : Nat) : Prop := ∀ d : Int,
    (∃ F : Word k → Word n, DB F d) ↔ (∃ G : Word n → Word k, LB G d)

theorem equal_small (hk : 0 < k) (hl : k < 4) (n : Nat) : Same k n := by
  intro d
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨A,hA⟩ := suffices_small hk hl (db_bounds h)
    exact ⟨_,good_lb hA⟩
  · rintro ⟨G,h⟩
    obtain ⟨A,hA⟩ := suffices_small hk hl (lb_bounds h)
    exact ⟨_,good_db hA⟩

theorem threshold (k : Nat) (hk : 0 < k) :
    (∃ n, k ≤ n ∧ ¬ Same k n) ↔ 4 ≤ k := by
  constructor
  · rintro ⟨n, _, h⟩
    exact Nat.le_of_not_gt (fun he => h (equal_small hk he n))
  · intro he
    obtain ⟨n,hn,d,hf,hg⟩ := separation k he
    refine ⟨n,hn,fun e => ?_⟩
    obtain ⟨G,h⟩ := (e d).mp hf
    exact hg G h
end Branch
