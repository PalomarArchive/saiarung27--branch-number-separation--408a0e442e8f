module

public import BranchSeparation.Edge

/-! Doubling, row multiplicities, and the strict bound for the two array sizes. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {n m : Nat}

def bar (x : Word n) : Word n := fun i => !(x i)
@[simp] theorem bar_bar (x : Word n) : bar (bar x) = x := by funext i; simp [bar]
theorem bar_put (a : Bool) (x : Word n) : bar (put a x) = put (!a) (bar x) := by
  funext i; cases i using Fin.cases <;> simp [bar]
theorem total_bar (f : Word n → Int) :
    total (cube n) (fun x => f (bar x)) = total (cube n) f := by
  induction n with
  | zero => simp [cube, nil_eq (bar nilW)]
  | succ n ih =>
    rw [cs, cs f]
    simp only [bar_put, Bool.not_false, Bool.not_true]
    rw [ih (fun x => f (put true x)), ih (fun x => f (put false x)), Int.add_comm]

theorem chi_bar (s x : Word n) :
    chi s (bar x) = (if wt s % 2 = 0 then 1 else -1)*chi s x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← put_rest s, ← put_rest x, bar_put, chi_put, chi_put, wt_put, ih]
    cases s 0 <;> cases x 0 <;> simp [bit, sign] <;>
      split <;> split <;> first | omega | grind

def doubled (f : Word n → Int) (x : Word (n+1)) :=
  if x 0 then f (bar (rest x)) else f (rest x)

theorem double_count (f : Word n → Int) :
    total (cube (n+1)) (doubled f) = 2*total (cube n) f := by
  rw [cs]; simp [doubled, total_bar]; grind

theorem double_vanish (f : Word n → Int) (d : Int) (he : d%2=0) (hv : Vanishes f (d-1)) :
    Vanishes (doubled f) d := by
  intro s hp hl
  rw [← put_rest s, wt_put] at hp hl
  rw [← put_rest s, walsh_put]
  have e (r : Word n) : walsh (fun x => f (bar x)) r =
      (if wt r % 2 = 0 then 1 else -1)*walsh f r := by
    unfold walsh
    rw [←total_bar (fun x => chi r x * f (bar x)), ←tmul]
    simp only [bar_bar, chi_bar, Int.mul_assoc]
  simp only [doubled, put_z, rest_put, Bool.false_eq_true, ↓reduceIte, e]
  have nn := wt_nn (rest s)
  by_cases h : 0 < wt (rest s) ∧ wt (rest s) < d-1
  · rw [hv _ h.1 h.2]; simp
  · cases h0 : s 0 <;> simp [h0, sign, bit] at * <;> split <;> grind

open scoped Classical in
noncomputable def rows (R : Word m → Word n) (x : Word n) :=
  total (cube m) (fun y => if R y = x then 1 else 0)

theorem rows_nn (R : Word m → Word n) (x : Word n) : 0 ≤ rows R x := by
  apply tnn; intro; split <;> decide
theorem integrate (R : Word m → Word n) (g : Word n → Int) :
    total (cube n) (fun x => g x * rows R x) = total (cube m) (fun y => g (R y)) := by
  classical
  unfold rows
  simp only [←tmul]
  rw [swap (cube n) (cube m) (fun x y => g x * (if R y = x then 1 else 0))]
  apply tc; intro y
  refine Eq.trans ?_ (delta (R y) g)
  apply tc; intro x; split <;> simp

theorem rows_size (R : Word m → Word n) :
    total (cube n) (rows R) = (2:Int)^m := by
  simpa only [Int.one_mul, cconst, Int.mul_one] using integrate R (fun _ => 1)
theorem rows_walsh (R : Word m → Word n) (s : Word n) :
    walsh (rows R) s = total (cube m) (fun y => chi s (R y)) := integrate R (chi s)

theorem forbidden (R : Word m → Word n) (k : Nat) (h : n=k+m)
    (d b a : Int) (hd : (n:Int) ≤ 2*d) (hb : 0 ≤ b) (hc : Cap n d b)
    (bad : 2*d*(8*d*n+b) <
      (2:Int)^k*(n*(4*(2*a+1)*d - (2:Int)^k*(a*(a+1)))+b*(2*d-n))) :
    ¬ Vanishes (rows R) d := by
  intro hv
  have t := edge_bound _ d b a _ (rows_nn R) (rows_size R) hv hd hb hc
  rw [show (2:Int)^n = (2:Int)^k*(2:Int)^m by rw [h, Int.pow_add]] at t
  have hp : 0 < (2:Int)^m := Int.pow_pos (by decide)
  have := Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right bad hp) hp
  grind

theorem no19 (f : Word 19 → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : total (cube 19) f = 32768) : ¬ Vanishes f 10 := by
  intro hv
  have h := edge_bound f 10 160 2 32768 hn ht hv (by decide) (by decide) cap_19
  revert h
  decide

theorem no18 (f : Word 18 → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : total (cube 18) f = 16384) : ¬ Vanishes f 9 := by
  intro hv
  apply no19 (doubled f) (fun x => by unfold doubled; split <;> apply hn)
    (by rw [double_count, ht]; decide)
  exact double_vanish f 10 (by decide) hv

theorem no34 (f : Word 34 → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : total (cube 34) f = (2:Int)^30) : ¬ Vanishes f 18 := by
  intro hv
  have h := edge_bound f 18 512 4 _ hn ht hv (by decide) (by decide) (cap_general 34 18)
  revert h
  decide

theorem no33 (f : Word 33 → Int) (hn : ∀ x, 0 ≤ f x)
    (ht : total (cube 33) f = (2:Int)^29) : ¬ Vanishes f 17 := by
  intro hv
  apply no34 (doubled f) (fun x => by unfold doubled; split <;> apply hn)
    (by rw [double_count, ht]; decide)
  exact double_vanish f 18 (by decide) hv
end Branch
