import Juntas.Probability
import Mathlib.Tactic.Ring

/-! Walsh analysis, with false mapped to +1. The autocorrelation proof uses
one expansion, so the inversion and influence identities share a normalization. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def signBit (x : Bool) : ℝ := if x then -1 else 1

@[simp] theorem signBit_sq (x : Bool) : signBit x ^ 2 = 1 := by
  cases x <;> norm_num [signBit]

@[simp] theorem signBit_abs (x : Bool) : |signBit x| = 1 := by
  cases x <;> simp [signBit]

theorem signBit_xor (x y : Bool) : signBit (x ^^ y) = signBit x * signBit y := by
  cases x <;> cases y <;> norm_num [signBit]

def shift {ι : Type} (x z : Cube ι) : Cube ι := fun i => x i ^^ z i

theorem shift_involutive {ι : Type} (z : Cube ι) :
    Function.Involutive (fun x => shift x z) := by
  intro x
  funext i
  simp [shift]

variable {ι : Type} [DecidableEq ι]

def unitBit (i : ι) : Cube ι := fun j => decide (j = i)

def flipBit (i : ι) (x : Cube ι) : Cube ι := shift x (unitBit i)

@[simp] theorem flipBit_self (i : ι) (x : Cube ι) : flipBit i x i = !(x i) := by
  simp [flipBit,shift,unitBit]

theorem flipBit_other {i j : ι} (hne : j ≠ i) (x : Cube ι) : flipBit i x j = x j := by
  simp [flipBit,shift,unitBit,hne]

@[simp] theorem flipBit_flipBit (i : ι) (x : Cube ι) : flipBit i (flipBit i x) = x :=
  shift_involutive (unitBit i) x

theorem relevant_iff {f : Cube ι → Bool} {i : ι} :
    Relevant f i ↔ ∃ x, f x ≠ f (flipBit i x) := by
  constructor
  · rintro ⟨x,y,hxy,hn⟩
    have h : x i ≠ y i := by
      intro he
      apply hn
      congr 1
      funext j
      by_cases hj : j = i
      · exact hj.symm ▸ he
      exact hxy j hj
    have eq : flipBit i x = y := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [flipBit_self]
        cases he : x i <;> cases hy : y i <;> simp_all
      rw [flipBit_other hj,hxy j hj]
    exact ⟨x, by rw [eq]; exact hn⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,flipBit i x,fun j hj => (flipBit_other hj _).symm,hx⟩

variable [Fintype ι]

def supp (s : Cube ι) : Finset ι := univ.filter fun i => s i = true

omit [DecidableEq ι] in
@[simp] theorem mem_supp {s : Cube ι} {i : ι} : i ∈ supp s ↔ s i = true := by
  simp [supp]

def chi (s x : Cube ι) : ℝ := ∏ i, if s i then signBit (x i) else 1

def hat (g : Cube ι → ℝ) (s : Cube ι) := avg fun x => g x * chi s x

omit [DecidableEq ι] in
theorem chi_shift (s x z : Cube ι) : chi s (shift x z) = chi s x * chi s z := by
  unfold chi
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases h : s i <;> simp [shift,signBit_xor]

theorem chi_unitBit (s : Cube ι) (i : ι) : chi s (unitBit i) = signBit (s i) := by
  unfold chi
  rw [prod_eq_single i]
  · cases h : s i <;> simp [unitBit,signBit]
  · intro j _ hj
    simp [unitBit,hj,signBit]
  · simp

theorem walsh_kernel (x y : Cube ι) :
    ∑ s, chi s x * chi s y = if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  let w (i : ι) (b : Bool) := (if b then signBit (x i) else 1) * (if b then signBit (y i) else 1)
  have h (i : ι) : ∑ b, w i b = if x i = y i then 2 else 0 := by
    unfold w
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> norm_num [signBit]
  calc
    _ = ∑ s : Cube ι, ∏ i, w i (s i) := by simp only [w,chi,prod_mul_distrib]
    _ = ∏ i, ∑ b, w i b := (Fintype.prod_sum w).symm
    _ = _ := by
      simp_rw [h]
      rw [Fintype.prod_ite_zero]
      simp [funext_iff,Cube]

theorem inversion (g : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, hat g s * chi s x = g x := by
  calc
    _ = ∑ s, avg fun y => g y * chi s y * chi s x := by
      apply sum_congr rfl
      intro s _
      rw [avg_mul_right]
      rfl
    _ = avg (fun y => g y * ∑ s, chi s y * chi s x) := by
      simp only [mul_sum,← mul_assoc]
      rw [avg_sum univ (fun y s => g y * chi s y * chi s x)]
    _ = g x := by
      simp_rw [walsh_kernel]
      simp [avg,mul_ite]

theorem autocorr (g : Cube ι → ℝ) (z : Cube ι) :
    avg (fun x => g x * g (shift x z)) = ∑ s, hat g s ^ 2 * chi s z := by
  have h (x : Cube ι) :
      g x * g (shift x z) = ∑ s, (g x * chi s x) * (hat g s * chi s z) := by
    rw [← inversion g (shift x z),mul_sum]
    apply sum_congr rfl
    intro s _
    rw [chi_shift]
    ring
  simp_rw [h]
  rw [avg_sum univ (fun x s => g x * chi s x * (hat g s * chi s z))]
  apply sum_congr rfl
  intro s _
  rw [avg_mul_right,pow_two,mul_assoc]
  rfl

theorem parseval_sign (f : Cube ι → Bool) :
    ∑ s, hat (signBit ∘ f) s ^ 2 = 1 := by
  have h := autocorr (signBit ∘ f) (fun _ => false)
  have h0 : ∀ x : Cube ι, shift x (fun _ => false) = x := fun x => by funext i; simp [shift]
  have h1 : ∀ s : Cube ι, chi s (fun _ => false) = 1 := by simp [chi,signBit]
  simpa only [h0,← sq,Function.comp_apply,signBit_sq,h1,mul_one,avg_const] using h.symm

def influence (f : Cube ι → Bool) (i : ι) :=
  mass fun x => f x ≠ f (flipBit i x)

theorem influence_fourier (f : Cube ι → Bool) (i : ι) :
    influence f i = ∑ s : Cube ι, if s i then hat (signBit ∘ f) s ^ 2 else 0 := by
  have hs := autocorr (signBit ∘ f) (unitBit i)
  have eq (x : Cube ι) : (signBit ∘ f) x * (signBit ∘ f) (shift x (unitBit i)) =
      1 - 2 * (if f x ≠ f (flipBit i x) then (1 : ℝ) else 0) := by
    change signBit (f x) * signBit (f (flipBit i x)) = _
    cases f x <;> cases f (flipBit i x) <;> norm_num [signBit]
  have e (s : Cube ι) : hat (signBit ∘ f) s ^ 2 * chi s (unitBit i) =
      hat (signBit ∘ f) s ^ 2 - 2 * (if s i then hat (signBit ∘ f) s ^ 2 else 0) := by
    rw [chi_unitBit]
    cases s i <;> simp [signBit]
    ring
  simp_rw [eq,e] at hs
  rw [avg_sub,avg_const,avg_mul,sum_sub_distrib,← mul_sum,parseval_sign] at hs
  calc
    _ = avg (fun x => if f x ≠ f (flipBit i x) then (1:ℝ) else 0) := by
      unfold influence mass
      apply congrArg avg
      funext x
      by_cases h : f x ≠ f (flipBit i x) <;> simp [h]
    _ = _ := by linarith

theorem hat_supported {f : Cube ι → Bool} {S : Finset ι} (h : Depends f S)
    {s : Cube ι} (hs : hat (signBit ∘ f) s ≠ 0) : supp s ⊆ S := by
  intro i hi
  by_contra hn
  have hzero (x : Cube ι) : f x = f (flipBit i x) := by
    apply h
    exact fun j hj => (flipBit_other (show j ≠ i from fun he => hn (he ▸ hj)) x).symm
  let e := (shift_involutive (unitBit i)).toPerm
  have ha : hat (signBit ∘ f) s = avg (fun x => (-1) * ((signBit ∘ f) x * chi s x)) := by
    apply avg_equiv e
    intro x
    change signBit (f x) * chi s x = (-1) * (signBit (f (flipBit i x)) * chi s (shift x (unitBit i)))
    rw [← hzero,chi_shift,chi_unitBit,mem_supp.mp hi]
    cases f x <;> simp [signBit]
  rw [avg_mul] at ha
  unfold hat at hs ha
  exact hs (by linarith)

end Juntas
