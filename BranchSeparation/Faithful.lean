module

public import BranchSeparation.Variance

/-! Checks that the definitions used in the main statements are the usual ones.
The enumeration `cube` lists every word exactly once, `chi` is the usual
character given by the parity of the bitwise product, and the pair condition
`DB` is the condition on nonzero differentials. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {k n : Nat}

theorem put_false_inj {x y : Word n} (b : Bool) (h : put b x = put b y) : x = y :=
  (put_eq.mp h).2

/-- Every binary word occurs in the enumeration, and none is repeated. -/
theorem cube_complete (n : Nat) : (cube n).Nodup ∧ ∀ x : Word n, x ∈ cube n := by
  refine ⟨?_, member⟩
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have m (b : Bool) : ((cube n).map (put b)).Nodup :=
      List.Pairwise.map _ (fun _ _ ne e => ne (put_false_inj b e)) ih
    rw [cube, List.nodup_append]
    refine ⟨m false, m true, ?_⟩
    intro a ha b hb e
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (put_eq.mp e).1

/-- The character is the sign of the parity of the number of common ones. -/
theorem chi_parity (s x : Word n) :
    chi s x = if wt (project s x) % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : project s x = put (s 0 && x 0) (project (rest s) (rest x)) := by
      rw [← put_rest (project s x)]; rfl
    rw [chi, ih, e, wt_put]
    have nn := wt_nn (project (rest s) (rest x))
    cases s 0 <;> cases x 0 <;> simp [sign, bit] <;>
      split <;> split <;> omega

theorem xor_cancel (x a : Word n) : xorW x (xorW x a) = a := by
  funext i; simp [xorW]

/-- The pair condition is the usual one on differentials: whenever a nonzero
input difference a can produce the output difference b, wt a + wt b is at least d. -/
theorem db_differential (F : Word k → Word n) (d : Int) :
    DB F d ↔ ∀ (a : Word k) (b : Word n), a ≠ zero k →
      (∃ x, xorW (F x) (F (xorW x a)) = b) → d ≤ wt a + wt b := by
  constructor
  · rintro h a b ha ⟨x, rfl⟩
    have ne : x ≠ xorW x a := by
      intro e; apply ha
      have q := xor_cancel x a
      rw [← e] at q
      rw [← q]; funext i; simp [xorW, zero]
    have t := h x (xorW x a) ne
    rwa [← wt_xor, ← wt_xor, xor_cancel] at t
  · intro h x y ne
    have t := h (xorW x y) _ (xor_ne_zero ne) ⟨x, rfl⟩
    rwa [xor_cancel, wt_xor, wt_xor] at t
end Branch
