module

public import BranchSeparation.Branch

/-! One generator matrix gives lower bounds for both optimization problems.
The columns of the identity block are implicit. -/
set_option autoImplicit false

@[expose] public section

namespace Branch
variable {k n m : Nat}
def xorW (x y : Word n) : Word n := fun i => x i ^^ y i
theorem rest_xor (x y : Word (n+1)) : rest (xorW x y) = xorW (rest x) (rest y) := rfl
theorem wt_xor (x y : Word n) : wt (xorW x y) = dist x y := by
  apply tc; intro i
  change bit (x i ^^ y i) = _
  cases x i <;> cases y i <;> decide
theorem xor_ne_zero {x y : Word n} (h : x ≠ y) : xorW x y ≠ zero n := by
  intro e
  apply h; funext i
  have q := congrFun e i
  change (x i ^^ y i) = false at q
  simpa using q

theorem chi_xor (s x y : Word n) : chi s (xorW x y) = chi s x * chi s y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : sign (s 0 && (xorW x y) 0) = sign (s 0 && x 0)*sign (s 0 && y 0) := by
      unfold xorW; cases s 0 <;> cases x 0 <;> cases y 0 <;> decide
    simp only [chi, rest_xor, ih, e]
    grind

theorem sign_sign (s x : Word n) : sign (decide (chi s x = -1)) = chi s x := by
  have u : xorW x x = zero n := by funext i; simp [xorW, zero]
  have v := chi_xor s x x
  rw [u, chi_swap, chi_zero] at v
  have low := consecutive (chi s x)
  have high := consecutive (-chi s x)
  unfold sign; split <;> grind

abbrev Mat (k n : Nat) := Fin n → Word k
def mask (A : Mat k n) (b : Word k) : Word n := fun i => decide (chi b (A i) = -1)
def syndrome : {n : Nat} → Mat k n → Word n → Word k
  | 0, _, _ => zero k
  | _+1, A, x => let u := syndrome (fun i => A i.succ) (rest x)
                 if x 0 then xorW (A 0) u else u

theorem transpose (A : Mat k n) (x : Word n) (b : Word k) :
    chi b (syndrome A x) = chi (mask A b) x := by
  induction n with
  | zero => rw [syndrome, chi_swap, chi_zero]; rfl
  | succ n ih =>
    have e : rest (mask A b) = mask (fun i => A i.succ) b := rfl
    conv => rhs; rw [chi, e]
    rw [syndrome]
    cases x 0 <;> simp [chi_xor, ih, sign_sign, show mask A b 0 = decide (chi b (A 0) = -1)
      from rfl, show sign false = 1 from rfl]

theorem mask_xor (A : Mat k n) (x y : Word k) :
    mask A (xorW x y) = xorW (mask A x) (mask A y) := by
  funext i
  have h := sign_sign x (A i)
  have j := sign_sign y (A i)
  simp only [mask, xorW] at ⊢
  rw [show chi (xorW x y) (A i) = chi x (A i)*chi y (A i) by
        rw [chi_swap, chi_swap x, chi_swap y]; exact chi_xor _ x y]
  unfold sign at h j
  split at h <;> split at j <;> rw [← h, ← j] <;> decide

theorem cross_zero (s t : Word n) (h : s ≠ t) :
    total (cube n) (fun x => chi s x * chi t x) = 0 := by
  have ex : ∃ i, s i ≠ t i := Classical.byContradiction (fun no =>
    h (funext fun i => Classical.byContradiction (fun ne => no ⟨i, ne⟩)))
  obtain ⟨i, hi⟩ := ex
  have step (x : Word n) : chi s (flip i x) * chi t (flip i x) =
      (-1)*(chi s x * chi t x) := by
    rw [chi_flip, chi_flip]
    revert hi; cases s i <;> cases t i <;> simp [sign] <;> grind
  have a := total_flip i (fun x => chi s x * chi t x)
  rw [tc step, tmul] at a
  omega

def Good (A : Mat k n) (d : Int) := ∀ b, b ≠ zero k → d ≤ wt b + wt (mask A b)
theorem good_db {A : Mat k n} {d : Int} (h : Good A d) : DB (mask A) d := by
  intro x y ne
  have e := h _ (xor_ne_zero ne)
  rw [mask_xor, wt_xor, wt_xor] at e
  exact e
theorem good_lb {A : Mat k n} {d : Int} (h : Good A d) : LB (syndrome A) d := by
  intro a b hp hl
  simp only [transpose]
  apply cross_zero; intro e
  subst a
  by_cases hz : b = zero k
  · subst b
    have q : mask A (zero k) = zero n := by funext i; simp [mask, chi_zero, zero]
    rw [q, wt_zero, wt_zero] at hp; omega
  · have := h b hz; omega

def block : {n : Nat} → Mat k n → Mat k m → Mat k (m+n)
  | 0, _, B => B
  | _+1, A, B => Fin.cases (A 0) (block (fun i => A i.succ) B)
theorem wt_block (A : Mat k n) (B : Mat k m) (b : Word k) :
    wt (mask (block A B) b) = wt (mask A b)+wt (mask B b) := by
  induction n with
  | zero => rw [block, show wt (mask A b) = 0 by rfl, Int.zero_add]
  | succ n ih =>
    unfold wt at *
    change total (idx (m+n+1)) (fun i => bit (mask (block A B) b i)) = _
    rw [isucc (n := m+n), isucc (n := n)]
    simp only [mask, block, Fin.cases_zero, Fin.cases_succ]
    have eq := ih (fun i => A i.succ)
    unfold mask at eq
    rw [Int.add_assoc]
    exact congrArg (fun z => bit (mask A b 0) + z) eq
end Branch
