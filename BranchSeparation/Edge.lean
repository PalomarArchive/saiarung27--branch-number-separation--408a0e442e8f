module

public import BranchSeparation.Walsh

/-! An integer version of the variance certificate. Q = 2^n is left uncleared
until the end. No assumption about a probability distribution is needed. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {n : Nat}

def Vanishes (f : Word n → Int) (d : Int) : Prop :=
  ∀ s, 0 < wt s → wt s < d → walsh f s = 0

def neighborhood (d : Int) (f : Word n → Int) (x : Word n) :=
  adj f x + (2*d-n)*f x

theorem wh_neighborhood (f : Word n → Int) (s : Word n) (d : Int) :
    walsh (neighborhood d f) s = 2*(d-wt s)*walsh f s := by
  unfold neighborhood; rw [walsh_add, walsh_scale, walsh_adj]; grind

theorem sum_neighborhood (f : Word n → Int) (d : Int) :
    total (cube n) (neighborhood d f) = 2*d*total (cube n) f := by
  simpa only [walsh_zero, wt_zero, Int.sub_zero] using wh_neighborhood f (zero n) d

/-- Sum the two directed versions of the integer inequality
(z-a)(z-a-1) >= 0. The terms linear in z are kept exact. -/
theorem one_direction (g : Word n → Int) (a : Int) (i : Fin n) :
    2*(2*a+1)*total (cube n) g - (2:Int)^n*(a*(a+1)) ≤
      total (cube n) (fun x => 2*g x*(g x + g (flip i x))) := by
  let u (x : Word n) := g x*g x - (2*a+1)*g x
  have p (x : Word n) :
      u x + u (flip i x) + 2*g x*g (flip i x) + a*(a+1) ≥ 0 := by
    have h := consecutive (g x + g (flip i x) - a)
    unfold u
    grind
  have h := tnn (l := cube n) p
  rw [tadd, tadd, tadd, total_flip, cconst] at h
  unfold u at h
  rw [tsub, tmul] at h
  have e (x : Word n) : 2*g x*(g x + g (flip i x)) =
      2*(g x*g x) + 2*g x*g (flip i x) := by grind
  rw [tc e, tadd, tmul]
  grind

theorem all_directions (g : Word n → Int) (a : Int) :
    (n:Int)*(2*(2*a+1)*total (cube n) g - (2:Int)^n*(a*(a+1))) ≤
      total (cube n) (fun x => g x * (2*((n:Int)*g x+adj g x))) := by
  have h := tle (l := idx n) (one_direction g a)
  rw [iconst, swap (idx n) (cube n) (fun i x => 2*g x*(g x+g (flip i x)))] at h
  apply Int.le_trans h
  apply tle; intro x
  rw [tmul, tadd, iconst]
  unfold adj; grind

def testFn (b : Int) (f g : Word n → Int) (x : Word n) : Int :=
  2*((n:Int)*g x + adj g x) + b*f x

theorem wh_test (b d : Int) (f : Word n → Int) (s : Word n) :
    walsh (testFn b f (neighborhood d f)) s =
      (8*(d-wt s)*(n-wt s)+b)*walsh f s := by
  unfold testFn
  rw [walsh_add, walsh_scale, walsh_add, walsh_scale, walsh_adj, walsh_scale,
    wh_neighborhood]
  grind

def Cap (n d b : Int) := ∀ w : Int, d ≤ w → w ≤ n → 8*(w-d)*(n-w) ≤ b

theorem cap_general (n d : Int) : Cap n d (2*(n-d)*(n-d)) := by
  intro w _ _
  have := sq (n+d-2*w)
  grind

theorem cap_19 : Cap 19 10 160 := by
  intro w _ _
  have := consecutive (w-14)
  grind

theorem upper (f : Word n → Int) (d b : Int) (hv : Vanishes f d)
    (hc : Cap n d b) :
    (2:Int)^n * total (cube n)
        (fun x => neighborhood d f x * testFn b f (neighborhood d f) x) ≤
      2*d*(8*d*n+b)*total (cube n) f*total (cube n) f := by
  classical
  let g := neighborhood d f
  let h := testFn b f g
  have step (s : Word n) :
      walsh g s * walsh h s ≤
      if zero n = s then walsh g s * walsh h s else 0 := by
    split
    · exact Int.le_refl _
    · rename_i hs
      unfold h g
      rw [wh_test, wh_neighborhood]
      by_cases hl : wt s < d
      · rw [hv s (wt_pos s (Ne.symm hs)) hl]; simp
      · have lim := hc (wt s) (by omega) (wt_le s)
        have j : 0 ≤ 8*(d-wt s)*(n-wt s)+b := by grind
        have hprod := Int.mul_nonneg (Int.mul_nonneg
          (show 0 ≤ 2*(wt s-d) by omega) j) (sq (walsh f s))
        grind
  have hsum := tle (l := cube n) step
  rw [delta (zero n) (fun s => walsh g s * walsh h s), parseval] at hsum
  apply Int.le_trans hsum
  unfold h g
  rw [wh_test, wh_neighborhood, wt_zero, walsh_zero]
  grind

theorem lower (f : Word n → Int) (d b a : Int) (hn : ∀ x, 0 ≤ f x)
    (hd : (n:Int) ≤ 2*d) (hb : 0 ≤ b) :
    (n:Int)*(2*(2*a+1)*(2*d*total (cube n) f) - (2:Int)^n*(a*(a+1))) +
      b*((2*d-n)*total (cube n) f) ≤
      total (cube n) (fun x => neighborhood d f x * testFn b f (neighborhood d f) x) := by
  let g := neighborhood d f
  have z := all_directions (neighborhood d f) a
  rw [sum_neighborhood] at z
  have p (x : Word n) : b*((2*d-n)*f x) ≤ g x * (b*f x) := by
    have nn : 0 ≤ adj f x := tnn (fun i => hn (flip i x))
    have h1 := Int.mul_nonneg hb (Int.mul_nonneg nn (hn x))
    have h2 := Int.mul_nonneg hb (Int.mul_nonneg (show 0 ≤ 2*d-n by omega)
      (consecutive (f x)))
    unfold g neighborhood
    grind
  have u := tle (l := cube n) p
  rw [tmul, tmul] at u
  unfold testFn
  simp only [Int.mul_add (neighborhood d f _) (2 * _) (b * _), tadd]
  exact Int.add_le_add z u

/-- T is the number of rows counted with multiplicity. The integer a may be
chosen freely. The optimal choice is the floor of 4*d*T/2^n. -/
theorem edge_bound (f : Word n → Int) (d b a T : Int)
    (hn : ∀ x, 0 ≤ f x) (ht : total (cube n) f = T) (hv : Vanishes f d)
    (hd : (n:Int) ≤ 2*d) (hb : 0 ≤ b) (hc : Cap n d b) :
    (2:Int)^n * ((n:Int)*(2*(2*a+1)*(2*d*T) - (2:Int)^n*(a*(a+1))) +
       b*((2*d-n)*T)) ≤ 2*d*(8*d*n+b)*T*T := by
  subst T
  have pos : 0 ≤ (2:Int)^n := Int.pow_nonneg (by decide)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (lower f d b a hn hd hb) pos) (upper f d b hv hc)
end Branch
