import BranchSeparation.Seed
/-! The infinite family via one fixed seed and a distance-doubling construction.
For codeword c=(x,F(x)), use (b,c,b,c xor (b,...,b)). Opposite halves
give complementary distances and two extra disagreements. -/
set_option autoImplicit false
namespace Branch
variable {k n : Nat}

theorem dist_bar (x y : Word n) : dist (bar x) (bar y) = dist x y := by
  apply tc; intro i; simp [bar]
theorem dist_cross (x y : Word n) : dist x y + dist x (bar y) = n := by
  unfold dist; rw [← tadd]
  have h (i : Fin n) : (if x i = y i then (0:Int) else 1) +
      (if x i = bar y i then 0 else 1) = 1 := by
    unfold bar; cases x i <;> cases y i <;> decide
  rw [tc h, iconst, Int.mul_one]
theorem dist_cross' (x y : Word n) : dist x y + dist (bar x) y = n := by
  have h := dist_cross (bar x) (bar y)
  rw [dist_bar, bar_bar] at h
  exact h

def grow (F : Word k → Word n) (y : Word (k+1)) : Word (n+k+1+n) :=
  let x := rest y
  join (F x) (put (y 0) (if y 0 then bar (graph F x) else graph F x))

theorem grow_db (F : Word k → Word n) (d : Int) (hf : DB F d)
    (hl : (n:Int)+k+2 = 2*d) : DB (grow F) (2*d) := by
  intro x y ne
  rw [←put_rest x, ←put_rest y] at ne ⊢
  simp only [grow, dist_join, rest_put, put_z, dist_put]
  have eq : dist (graph F (rest x)) (graph F (rest y)) =
      dist (rest x) (rest y) + dist (F (rest x)) (F (rest y)) := dist_join _ _ _ _
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp only [hx, hy, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, dist_bar] at ne ⊢
  · have := hf (rest x) (rest y) (fun e => ne (congrArg (put _) e)); omega
  · have := dist_cross (graph F (rest x)) (graph F (rest y)); omega
  · have := dist_cross' (graph F (rest x)) (graph F (rest y)); omega
  · have := hf (rest x) (rest y) (fun e => ne (congrArg (put _) e)); omega

def large : Nat → Nat
  | 0 => 61
  | r+1 => large r + (5+r) + 1 + large r

theorem size_large (r : Nat) :
    (large r : Int) + ((5+r:Nat):Int) + 2 = 68*(2:Int)^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [large, Int.pow_succ]
    simp only [Int.natCast_add, Int.natCast_succ] at *
    omega

theorem large_ge (r : Nat) : 5+r ≤ large r := by
  induction r with
  | zero => decide
  | succ r ih => rw [large]; omega

theorem large_witness (r : Nat) :
    ∃ F : Word (5+r) → Word (large r), DB F (34*(2:Int)^r) := by
  induction r with
  | zero => exact ⟨seed, seed_checked⟩
  | succ r ih =>
    obtain ⟨F, hf⟩ := ih
    have hl := size_large r
    have t := grow_db F _ hf (by omega)
    rw [Int.pow_succ, show 34*((2:Int)^r*2) = 2*(34*(2:Int)^r) by grind]
    exact ⟨_,t⟩

theorem M_eq (r : Nat) : (2:Int)^(5+r) = 32*(2:Int)^r := by rw [Int.pow_add]; rfl

theorem familyD (r : Nat) : OptD (5+r) (large r) (34*(2:Int)^r) := by
  refine ⟨large_witness r, ?_⟩
  intro F hf
  have b := db_bound hf
  rw [M_eq, show (large r:Int)+((5+r:Nat):Int)=68*(2:Int)^r-2 by
    have := size_large r; omega] at b
  have := pow2pos r
  grind

private theorem arithmetic (L M d t : Int) (hp : 0 < t)
    (hl : L=68*t-2) (hm : M=32*t) (hd : d=34*t) :
    2*d*(8*d*L+2*(L-d)*(L-d)) <
      M*(L*(4*(2*4+1)*d - M*(4*(4+1))) + 2*(L-d)*(L-d)*(2*d-L)) := by
  subst L M d
  have p := Int.mul_nonneg (show 0 ≤ t by omega) (sq t)
  have q := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t-1 by omega)
  grind

theorem familyL (r : Nat) (G : Word (large r) → Word (5+r)) : ¬ LB G (34*(2:Int)^r) := by
  intro h
  have v := to_array h
  have hl : (((5+r)+large r:Nat):Int)=68*(2:Int)^r-2 := by
    have := size_large r; omega
  have hh := arithmetic _ _ _ _ (pow2pos r) hl (M_eq r) rfl
  exact forbidden (graph G) (5+r) rfl _ _ 4 (by omega)
    (by have := sq ((((5+r)+large r:Nat):Int)-34*(2:Int)^r); grind)
    (cap_general _ _) hh v

/-- M=2^k and D=17M/16. Here k=5+r and larger dimension n=2D-2-k. -/
theorem theorem2 (r : Nat) :
    5+r ≤ large r ∧ (large r:Int) + ((5+r:Nat):Int)+2 = 68*(2:Int)^r ∧
    OptD (5+r) (large r) (34*(2:Int)^r) ∧
    ∀ G : Word (large r) → Word (5+r), ¬LB G (34*(2:Int)^r) :=
  ⟨large_ge r, size_large r, familyD r, familyL r⟩

theorem separation (k : Nat) (hk : 4 ≤ k) : ∃ n, k ≤ n ∧ Gap k n := by
  by_cases he : k = 4
  · subst k; exact ⟨14, by decide, 9, ⟨_,d14⟩, lin14⟩
  obtain ⟨r, rfl⟩ : ∃ r, k=5+r := ⟨k-5, by omega⟩
  exact ⟨large r, large_ge r, _, large_witness r, familyL r⟩
end Branch
