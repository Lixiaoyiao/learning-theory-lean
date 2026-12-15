import Juntas.Fourier

/-! Binary matrix maps in bit coordinates, with the xor operation explicit. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {ι τ σ : Type}

def zeros (ι : Type) : Cube ι := fun _ => false

@[simp] theorem shift_zeros (x : Cube ι) : shift x (zeros ι) = x := by
  funext i; simp [shift,zeros]

@[simp] theorem zeros_shift (x : Cube ι) : shift (zeros ι) x = x := by
  funext i; simp [shift,zeros]

@[simp] theorem shift_cancel (x : Cube ι) : shift x x = zeros ι := by
  funext i; simp [shift,zeros]

theorem shift_assoc (x y z : Cube ι) : shift (shift x y) z = shift x (shift y z) := by
  funext i; simp [shift]

theorem shift_comm (x y : Cube ι) : shift x y = shift y x := by
  funext i; simp [shift,Bool.xor_comm]

theorem shift_eq_zeros (x y : Cube ι) : shift x y = zeros ι ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (fun z => shift z y) h
    simpa only [shift_assoc,shift_cancel,zeros_shift,shift_zeros] using h'
  · rintro rfl; exact shift_cancel _

def BinaryLinear (L : Cube ι → Cube τ) : Prop :=
  ∀ x y, L (shift x y) = shift (L x) (L y)

theorem BinaryLinear.zero {L : Cube ι → Cube τ} (h : BinaryLinear L) :
    L (zeros ι) = zeros τ := by
  simpa only [shift_cancel] using h (zeros ι) (zeros ι)

theorem BinaryLinear.comp {L : Cube ι → Cube τ} {M : Cube τ → Cube σ}
    (hL : BinaryLinear L) (hM : BinaryLinear M) : BinaryLinear (M ∘ L) := by
  intro x y
  simp only [Function.comp_apply,hL x y,hM (L x) (L y)]

def wt [Fintype ι] (x : Cube ι) : ℕ := (supp x).card

variable [Fintype ι]

@[simp] theorem wt_zeros : wt (zeros ι) = 0 := by simp [wt,supp,zeros]

theorem wt_eq_zero (x : Cube ι) : wt x = 0 ↔ x = zeros ι := by
  constructor
  · intro h
    have he := card_eq_zero.mp h
    funext i
    by_cases h' : x i = true
    · have := mem_supp.mpr h'
      rw [he] at this
      exact (notMem_empty _ this).elim
    simp [zeros,h']
  · rintro rfl
    exact wt_zeros

theorem wt_shift (x y : Cube ι) : wt (shift x y) ≤ wt x + wt y := by
  apply le_trans _ (card_union_le (supp x) (supp y))
  apply card_le_card
  intro i hi
  simp only [mem_supp,shift,mem_union] at hi ⊢
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem wt_le (x : Cube ι) : wt x ≤ Fintype.card ι := card_le_univ (supp x)

def negWord (x : Cube ι) : Cube ι := fun i => !(x i)

omit [Fintype ι] in
@[simp] theorem negWord_neg (x : Cube ι) : negWord (negWord x) = x := by
  funext i; simp [negWord]

theorem wt_negWord (x : Cube ι) : wt (negWord x) = Fintype.card ι - wt x := by
  have h : supp (negWord x) = univ \ supp x := by
    ext i; simp [negWord]
  rw [wt,h,card_sdiff_of_subset (subset_univ _),card_univ,wt]

theorem wt_sum (x : Cube ι) :
    wt x = ∑ i, if x i then 1 else 0 := by
  simp [wt,supp]

theorem signBit_injective : Function.Injective signBit := by
  intro x y
  cases x <;> cases y <;> norm_num [signBit]

theorem chi_symm (x y : Cube ι) : chi x y = chi y x := by
  unfold chi
  exact prod_congr rfl fun i _ => by cases x i <;> cases y i <;> norm_num [signBit]

theorem chi_shift_left (x y z : Cube ι) : chi (shift x y) z = chi x z * chi y z := by
  rw [chi_symm,chi_shift,chi_symm z x,chi_symm z y]

theorem chi_sq (x y : Cube ι) : chi x y ^ 2 = 1 := by
  rw [pow_two,← chi_shift,shift_cancel]
  simp [chi,zeros,signBit]

def parity (s x : Cube ι) := decide (chi s x = -1)

theorem parity_sign (s x : Cube ι) : signBit (parity s x) = chi s x := by
  rcases sq_eq_one_iff.mp (chi_sq s x) with h|h <;> norm_num [parity,h,signBit]

theorem parity_shift (s x y : Cube ι) : parity s (shift x y) = (parity s x ^^ parity s y) := by
  apply signBit_injective
  rw [signBit_xor,parity_sign,parity_sign,parity_sign,chi_shift]

theorem parity_symm (s x : Cube ι) : parity s x = parity x s := by
  apply signBit_injective
  rw [parity_sign,parity_sign,chi_symm]

theorem parity_flip [DecidableEq ι] {s : Cube ι} {i : ι} (h : s i = true) (x : Cube ι) :
    parity s (flipBit i x) = !(parity s x) := by
  rw [flipBit,parity_shift]
  have he : parity s (unitBit i) = true := by
    apply signBit_injective
    rw [parity_sign,chi_unitBit,h]
  simp [he]

def mat (A : τ → Cube ι) (x : Cube ι) : Cube τ := fun j => parity (A j) x

theorem mat_linear (A : τ → Cube ι) : BinaryLinear (mat A) := by
  intro x y; funext j; exact parity_shift _ _ _

theorem mat_add (x : Cube ι) (A B : τ → Cube ι) :
    mat (fun j => shift (A j) (B j)) x = shift (mat A x) (mat B x) := by
  funext j
  change parity (shift (A j) (B j)) x = (parity (A j) x ^^ parity (B j) x)
  rw [parity_symm _ x,parity_symm (A j),parity_symm (B j)]
  exact parity_shift _ _ _

end Juntas
