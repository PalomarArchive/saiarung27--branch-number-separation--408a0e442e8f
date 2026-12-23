module

/-! Finite sums and binary vectors. All sums and distances in this project are unnormalized integers. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {α β : Type} {n m : Nat}

def total (l : List α) (f : α → Int) : Int := (l.map f).sum

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (l : List α) (f : α → Int) :
    total (x :: l) f = f x + total l f := by simp [total]
theorem total_map (l : List α) (g : α → β) (f : β → Int) :
    total (l.map g) f = total l (fun x => f (g x)) := by simp [total, Function.comp_def]
theorem total_append (a b : List α) (f : α → Int) :
    total (a ++ b) f = total a f + total b f := by simp [total]
theorem tc {l : List α} {f g : α → Int} (h : ∀ x, f x = g x) :
    total l f = total l g := by rw [funext h]
theorem tadd (l : List α) (f g : α → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; grind
theorem tsub (l : List α) (f g : α → Int) :
    total l (fun x => f x - g x) = total l f - total l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; grind
theorem tmul (l : List α) (c : Int) (f : α → Int) :
    total l (fun x => c * f x) = c * total l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; grind
theorem tmulR (l : List α) (f : α → Int) (c : Int) :
    total l (fun x => f x * c) = total l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; grind
theorem tconst (l : List α) (c : Int) :
    total l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]; grind
theorem swap (l : List α) (r : List β) (f : α → β → Int) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [tconst]
  | cons a l ih => simp only [total_cons, ih, tadd]
theorem tle {l : List α} {f g : α → Int} (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [total_cons]; exact Int.add_le_add (h x) ih
theorem tnn {l : List α} {f : α → Int} (h : ∀ x, 0 ≤ f x) :
    0 ≤ total l f := by
  have a := tle (l := l) (f := fun _ => 0) h
  simpa [tconst] using a

theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
    grind

theorem consecutive (x : Int) : 0 ≤ x*(x-1) := by
  by_cases h : 0 < x
  · exact Int.mul_nonneg (by omega) (by omega)
  · have a := Int.mul_nonneg (a := -x) (b := -(x-1)) (by omega) (by omega)
    grind

abbrev Word (n : Nat) := Fin n → Bool
def nilW : Word 0 := fun _ => false
def put (b : Bool) (x : Word n) : Word (n+1) := Fin.cases b x
def rest (x : Word (n+1)) : Word n := fun i => x i.succ
def zero (n : Nat) : Word n := fun _ => false
@[simp] theorem put_z (b : Bool) (x : Word n) : put b x 0 = b := rfl
@[simp] theorem put_s (b : Bool) (x : Word n) (i : Fin n) : put b x i.succ = x i :=
  Fin.cases_succ i
@[simp] theorem rest_put (b : Bool) (x : Word n) : rest (put b x) = x := funext (put_s b x)
theorem put_rest (x : Word (n+1)) : put (x 0) (rest x) = x := by
  funext i; cases i using Fin.cases <;> simp [rest]
theorem nil_eq (x : Word 0) : x = nilW := by funext i; exact Fin.elim0 i
theorem put_eq {a b : Bool} {x y : Word n} : put a x = put b y ↔ a = b ∧ x = y := by
  constructor
  · intro e; exact ⟨congrFun e 0, by simpa using congrArg rest e⟩
  · rintro ⟨rfl, rfl⟩; rfl

def cube : (n : Nat) → List (Word n)
  | 0 => [nilW]
  | n+1 => (cube n).map (put false) ++ (cube n).map (put true)

/-- The larger dimension in the infinite family. `Family.lean` proves its closed
form. It is defined here, after `cube`, so that Lean compiles both recursions with
one shared matcher, as it does in `Challenge.lean`. Comparator needs the compiled
terms to agree. -/
def large : Nat → Nat
  | 0 => 61
  | r+1 => large r + (5+r) + 1 + large r

theorem cs (f : Word (n+1) → Int) :
    total (cube (n+1)) f = total (cube n) (fun x => f (put false x)) +
    total (cube n) (fun x => f (put true x)) := by
  rw [cube, total_append, total_map, total_map]
@[simp] theorem cube_len (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]
theorem cconst (n : Nat) (c : Int) :
    total (cube n) (fun _ => c) = (2:Int)^n*c := by simp [tconst]
open scoped Classical in
theorem delta (a : Word n) (f : Word n → Int) :
    total (cube n) (fun x => if a = x then f x else 0) = f a := by
  induction n with
  | zero => simp [cube, nil_eq a]
  | succ n ih =>
    rw [← put_rest a, cs]
    cases a 0 <;> simp only [put_eq, Bool.false_eq_true, Bool.true_eq_false,
      true_and, false_and, ↓reduceIte, ih, cconst, Int.mul_zero, Int.zero_add, Int.add_zero]

abbrev idx (n : Nat) := List.finRange n
theorem isucc (f : Fin (n+1) → Int) :
    total (idx (n+1)) f = f 0 + total (idx n) (fun i => f i.succ) := by
  rw [idx, List.finRange_succ, total_cons, total_map]
theorem iconst (n : Nat) (c : Int) : total (idx n) (fun _ => c) = (n:Int)*c := by
  simp [tconst, idx]

def bit (a : Bool) : Int := if a then 1 else 0
def wt (x : Word n) := total (idx n) (fun i => bit (x i))
def dist (x y : Word n) := total (idx n) (fun i => if x i = y i then 0 else 1)
@[simp] theorem wt_put (a : Bool) (x : Word n) : wt (put a x) = bit a + wt x := by
  unfold wt; rw [isucc]; simp
@[simp] theorem dist_put (a b : Bool) (x y : Word n) :
    dist (put a x) (put b y) = (if a = b then 0 else 1) + dist x y := by
  cases a <;> cases b <;> simp [dist, isucc]
@[simp] theorem dist_self (x : Word n) : dist x x = 0 := by simp [dist, iconst]
@[simp] theorem wt_zero (n : Nat) : wt (zero n) = 0 := by simp [wt, zero, bit, iconst]
theorem wt_nn (x : Word n) : 0 ≤ wt x := by
  apply tnn; intro i; unfold bit; split <;> omega
theorem wt_le (x : Word n) : wt x ≤ (n:Int) := by
  have h : wt x ≤ total (idx n) (fun _ => 1) := by
    apply tle; intro i; unfold bit; split <;> omega
  simpa [iconst] using h
theorem wt_pos (x : Word n) (h : x ≠ zero n) : 0 < wt x := by
  induction n with
  | zero => exact False.elim (h ((nil_eq x).trans (nil_eq _).symm))
  | succ n ih =>
    rw [← put_rest x, wt_put]
    by_cases hz : rest x = zero n
    · have e : x 0 = true := by
        cases hx : x 0
        · apply False.elim; apply h
          rw [←put_rest x, hx, hz]
          funext i; cases i using Fin.cases <;> simp [zero]
        · rfl
      rw [e]; have := wt_nn (rest x); unfold bit; simp; omega
    · have := ih (rest x) hz; unfold bit; split <;> omega
end Branch
