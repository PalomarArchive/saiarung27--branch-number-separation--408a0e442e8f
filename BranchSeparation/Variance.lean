module

public import BranchSeparation.Consequences

/-! The exact floor in the general edge-variance lemma. The normalized
inequality is multiplied by n * Q^2, with Q = 2^n, so there are no divisions
except the two explicit floors. -/
set_option autoImplicit false

@[expose] public section

namespace Branch

theorem cap_exact (L d : Int) : Cap L d (8*((L-d)*(L-d)/4)) := by
  intro w _ _
  have h : 4*((w-d)*(L-w)) ≤ (L-d)*(L-d) := by
    have := sq (L+d-2*w)
    grind
  rw [Int.mul_assoc]
  omega

theorem variance {n : Nat} (f : Word n → Int) (d : Int)
    (hs : ArrayOfStrength f (d-1)) (hd : (n:Int) ≤ 2*d) :
    let Q := (2:Int)^n
    let T := total (cube n) f
    let a := (4*d*T)/Q
    let r := 4*d*T-a*Q
    (n:Int)*r*(Q-r) ≤
      8*(((n:Int)-d)*((n:Int)-d)/4)*(2*d*T*T-(2*d-n)*T*Q) := by
  have hv := uniform_vanish hs
  rw [Int.sub_add_cancel] at hv
  let a := (4*d*total (cube n) f)/(2:Int)^n
  have hb : 0 ≤ 8*(((n:Int)-d)*((n:Int)-d)/4) := by
    have := sq ((n:Int)-d)
    omega
  have h := edge_bound _ d _ a _ hs.1 rfl hv hd hb (cap_exact _ _)
  dsimp only
  unfold a at h
  grind
end Branch
