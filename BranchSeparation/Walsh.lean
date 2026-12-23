module

public import BranchSeparation.Cube

/-! Walsh characters of binary words, Parseval, and the cube adjacency operator. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {n : Nat}

def sign (b : Bool) : Int := if b then -1 else 1

def chi : {n : Nat} → Word n → Word n → Int
  | 0, _, _ => 1
  | _+1, s, x => sign (s 0 && x 0) * chi (rest s) (rest x)
@[simp] theorem chi_put (a b : Bool) (s x : Word n) :
    chi (put a s) (put b x) = sign (a && b) * chi s x := by
  rw [chi, put_z, put_z, rest_put, rest_put]
@[simp] theorem chi_zero (x : Word n) : chi (zero n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chi, show rest (zero (n+1)) = zero n from rfl, ih]; simp [sign, zero]
theorem chi_swap (s x : Word n) : chi s x = chi x s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chi, ih (rest s) (rest x), Bool.and_comm]

def walsh (f : Word n → Int) (s : Word n) : Int :=
  total (cube n) (fun x => chi s x * f x)

theorem walsh_zero (f : Word n → Int) : walsh f (zero n) = total (cube n) f := by
  simp [walsh]
theorem walsh_add (f g : Word n → Int) (s : Word n) :
    walsh (fun x => f x + g x) s = walsh f s + walsh g s := by
  simp only [walsh, Int.mul_add, tadd]
theorem walsh_scale (c : Int) (f : Word n → Int) (s : Word n) :
    walsh (fun x => c * f x) s = c * walsh f s := by
  unfold walsh; rw [← tmul]; apply tc; intro; grind
theorem walsh_put (a : Bool) (s : Word n) (f : Word (n+1) → Int) :
    walsh f (put a s) = walsh (fun x => f (put false x)) s +
      sign a * walsh (fun x => f (put true x)) s := by
  unfold walsh
  rw [cs, ← tmul]
  simp [sign, Int.mul_assoc]

theorem parseval (f g : Word n → Int) :
    total (cube n) (fun s => walsh f s * walsh g s) =
      (2:Int)^n * total (cube n) (fun x => f x * g x) := by
  induction n with
  | zero => simp [walsh, cube, chi]
  | succ n ih =>
    rw [cs, ←tadd, cs (fun x => f x * g x)]
    have p (s : Word n) :
        walsh f (put false s) * walsh g (put false s) +
        walsh f (put true s) * walsh g (put true s) =
        2 * (walsh (fun x => f (put false x)) s * walsh (fun x => g (put false x)) s +
             walsh (fun x => f (put true x)) s * walsh (fun x => g (put true x)) s) := by
      simp only [walsh_put, sign, ↓reduceIte, Bool.false_eq_true]
      grind
    rw [tc p, tmul, tadd, ih, ih, Int.pow_succ]
    grind

def flip (i : Fin n) (x : Word n) : Word n := fun j => if i = j then !(x j) else x j

@[simp] theorem flip_twice (i : Fin n) (x : Word n) : flip i (flip i x) = x := by
  funext j; simp [flip]; split <;> simp_all
theorem flip_head (b : Bool) (x : Word n) : flip 0 (put b x) = put (!b) x := by
  funext i; cases i using Fin.cases <;> simp [flip] <;> (intro h; have := congrArg Fin.val h; simp at this)
theorem flip_tail (b : Bool) (x : Word n) (i : Fin n) :
    flip i.succ (put b x) = put b (flip i x) := by
  funext j; cases j using Fin.cases <;> simp [flip] <;> (intro h; have := congrArg Fin.val h; simp at this)
theorem total_flip (i : Fin n) (f : Word n → Int) :
    total (cube n) (fun x => f (flip i x)) = total (cube n) f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [cs, cs f]
    cases i using Fin.cases with
    | zero => simp [flip_head, Int.add_comm]
    | succ j =>
      simp only [flip_tail]
      rw [ih j (fun x => f (put false x)), ih j (fun x => f (put true x))]

theorem chi_flip (s x : Word n) (i : Fin n) :
    chi s (flip i x) = sign (s i) * chi s x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [← put_rest x, ← put_rest s]
    cases i using Fin.cases with
    | zero =>
      rw [flip_head, chi_put, chi_put, put_z]
      cases s 0 <;> cases x 0 <;> simp [sign]
    | succ j => rw [flip_tail, chi_put, ih, put_s, chi_put]; grind

theorem walsh_flip (f : Word n → Int) (s : Word n) (i : Fin n) :
    walsh (fun x => f (flip i x)) s = sign (s i) * walsh f s := by
  unfold walsh
  rw [← total_flip i (fun x => chi s x * f (flip i x)), ← tmul]
  simp only [flip_twice, chi_flip, Int.mul_assoc]

def adj (f : Word n → Int) (x : Word n) := total (idx n) (fun i => f (flip i x))
theorem walsh_adj (f : Word n → Int) (s : Word n) :
    walsh (adj f) s = ((n:Int)-2*wt s)*walsh f s := by
  unfold walsh adj
  simp only [←tmul]
  rw [swap (cube n) (idx n) (fun x i => chi s x * f (flip i x))]
  change total (idx n) (fun i => walsh (fun x => f (flip i x)) s) = _
  simp only [walsh_flip, tmulR]
  have e (i : Fin n) : sign (s i) = 1 - 2*bit (s i) := by cases s i <;> decide
  rw [tc e, tsub, iconst, tmul, Int.mul_one]
  rw [tmul (cube n)]
  rfl
end Branch
