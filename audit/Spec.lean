module

import BranchSeparation

/-! Explicit target types. No declarations in the proof package import this file. -/
open Branch
set_option autoImplicit false

example : ∃ k n : Nat, 0 < k ∧ k ≤ n ∧ ∃ d : Int,
    (∃ F : Word k → Word n, ∀ x y, x ≠ y → d ≤ dist x y + dist (F x) (F y)) ∧
    (∀ G : Word n → Word k, ¬ ∀ (a : Word n) (b : Word k),
      0 < wt a + wt b → wt a + wt b < d →
        total (cube n) (fun x => chi a x * chi b (G x)) = 0) := openProblem1

example : (OptD 4 14 9 ∧ OptL 14 4 8) ∧ (OptD 4 15 10 ∧ OptL 15 4 9) ∧
    (OptD 4 29 17 ∧ OptL 29 4 16) ∧ (OptD 4 30 18 ∧ OptL 30 4 17) := theorem1

example (r : Nat) : 5+r ≤ large r ∧
    (large r : Int) + ((5+r : Nat) : Int) + 2 = 68*(2:Int)^r ∧
    OptD (5+r) (large r) (34*(2:Int)^r) ∧
    ∀ G : Word (large r) → Word (5+r), ¬ LB G (34*(2:Int)^r) := theorem2 r

example (k : Nat) (hk : 0 < k) : (∃ n, k ≤ n ∧ ¬ ∀ d : Int,
    (∃ F : Word k → Word n, DB F d) ↔ (∃ G : Word n → Word k, LB G d)) ↔
    4 ≤ k := threshold k hk

example (f : Word 18 → Int) (h : ArrayOfStrength f 8) : 17920 ≤ total (cube 18) f :=
  size18 f h
example (f : Word 19 → Int) (h : ArrayOfStrength f 9) : 35840 ≤ total (cube 19) f :=
  size19 f h
example : OptL 14 5 8 ∧ OptL 15 5 9 := ⟨five14, five15⟩
