import LeanPapers.DirectSums.Risk.FiniteSupportLocal
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Bounded expectations for atomic iid sampling and normalized finite restrictions. -/

open scoped BigOperators Classical
open Filter Set

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Z : Type*}

def atomicMass (p : PMF Z) (a : Z) : ℝ := (p a).toReal

theorem atomicMass_hasSum (p : PMF Z) : HasSum (atomicMass p) 1 := by
  have hs : Summable (atomicMass p) :=
    NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top p.tsum_coe_ne_top)
  have he : (∑' a, atomicMass p a) = 1 := by
    unfold atomicMass
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  exact he ▸ hs.hasSum

def atomicExpect (p : PMF Z) (f : Z → ℝ) : ℝ := ∑' a, atomicMass p a * f a

private theorem atomicTerm_summable (p : PMF Z) (f : Z → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    Summable (fun a => atomicMass p a * f a) :=
  .of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a).1)
    (fun a => (mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg).trans_eq (mul_one _))
    (atomicMass_hasSum p).summable

theorem atomicExpect_bounds (p : PMF Z) (f : Z → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ atomicExpect p f ∧ atomicExpect p f ≤ 1 := by
  unfold atomicExpect
  refine ⟨tsum_nonneg (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a).1), ?_⟩
  exact ((atomicTerm_summable p f hf).tsum_le_tsum
    (fun a => (mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg).trans_eq (mul_one _))
    (atomicMass_hasSum p).summable).trans_eq (atomicMass_hasSum p).tsum_eq

/-- Mass of a finite group of atoms. -/
def retainedAtomicMass (p : PMF Z) (S : Finset Z) : ℝ := ∑ a ∈ S, atomicMass p a

theorem retainedAtomicMass_le_one (p : PMF Z) (S : Finset Z) : retainedAtomicMass p S ≤ 1 :=
  ((atomicMass_hasSum p).summable.sum_le_tsum S (fun _ _ => ENNReal.toReal_nonneg)).trans_eq (atomicMass_hasSum p).tsum_eq

theorem exists_retainedAtomicMass_gt (p : PMF Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Z, 1-ε < retainedAtomicMass p S := by
  have h := (tendsto_order.1 (atomicMass_hasSum p)).1 (1-ε) (by linarith)
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp h
  exact ⟨S,hS S le_rfl⟩

/-- Normalize a positive-mass finite restriction of an atomic law. -/
def atomicTruncate (p : PMF Z) (S : Finset Z) (hS : 0 < retainedAtomicMass p S) : FiniteAtomLaw Z :=
  ⟨S, ⟨fun a => atomicMass p a.val / retainedAtomicMass p S,
    fun _ => div_nonneg ENNReal.toReal_nonneg hS.le, by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_coe_sort]
      exact mul_inv_cancel₀ hS.ne'⟩⟩

private theorem tsum_split_finset (S : Finset Z) {f : Z → ℝ} (hf : Summable f) :
    (∑' a, f a) = (∑ a ∈ S, f a) + ∑' a, (S : Set Z)ᶜ.indicator f a := by
  rw [sum_eq_tsum_indicator, ← (hf.indicator (S : Set Z)).tsum_add (hf.indicator (S : Set Z)ᶜ)]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ S <;> simp [ha, Set.indicator]

/-- Truncating one draw changes the expectation of a `[0,1]` payoff by at most the lost mass. -/
theorem atomicExpect_truncate_abs (p : PMF Z) (S : Finset Z) (hS : 0 < retainedAtomicMass p S)
    (f : Z → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |atomicExpect p f - (atomicTruncate p S hS).law.expect (fun a => f a.val)| ≤ 1-retainedAtomicMass p S := by
  let w := retainedAtomicMass p S
  let q := atomicTruncate p S hS
  let g (a : Z) := atomicMass p a * f a
  let comp (a : Z) := (S : Set Z)ᶜ.indicator g a
  let massComp := (S : Set Z)ᶜ.indicator (atomicMass p)
  have hg : Summable g := atomicTerm_summable p f hf
  have hmass : (∑' a, massComp a) = 1-w := by
    have he := tsum_split_finset S (atomicMass_hasSum p).summable
    rw [(atomicMass_hasSum p).tsum_eq] at he
    change 1 = w + ∑' a, massComp a at he
    linarith
  have hcomp₀ : 0 ≤ ∑' a, comp a := by
    apply tsum_nonneg
    intro a
    unfold comp Set.indicator g
    split
    · exact mul_nonneg ENNReal.toReal_nonneg (hf a).1
    · exact le_rfl
  have hcomp₁ : (∑' a, comp a) ≤ 1-w := by
    rw [← hmass]
    apply (hg.indicator (S : Set Z)ᶜ).tsum_le_tsum _ ((atomicMass_hasSum p).summable.indicator (S : Set Z)ᶜ)
    intro a
    unfold Set.indicator g
    split
    · exact (mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg).trans_eq (mul_one _)
    · exact le_rfl
  have hfin : (∑ a ∈ S, g a) = w * q.law.expect (fun a => f a.val) := by
    rw [← Finset.sum_coe_sort, Law.expect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change atomicMass p a.val * f a.val = w * (atomicMass p a.val / w * f a.val)
    field_simp [show w ≠ 0 from hS.ne']
  have he : atomicExpect p f = w * q.law.expect (fun a => f a.val) + ∑' a, comp a := by
    change (∑' a, g a) = _
    rw [tsum_split_finset S hg, hfin]
  have hq₀ : 0 ≤ q.law.expect (fun a => f a.val) := q.law.expect_nonneg _ (fun a => (hf a.val).1)
  have hq₁ : q.law.expect (fun a => f a.val) ≤ 1 := q.law.expect_le_one _ (fun a => (hf a.val).2)
  have hw : 0 ≤ 1-w := sub_nonneg.mpr (retainedAtomicMass_le_one p S)
  change |atomicExpect p f - q.law.expect (fun a => f a.val)| ≤ 1-w
  rw [he, abs_le]
  constructor
  · nlinarith only [hcomp₀, mul_le_mul_of_nonneg_left hq₁ hw]
  · nlinarith only [hcomp₁, mul_nonneg hw hq₀]

/-- Iterated independent draws from an atomic law. -/
def atomicIIDExpect (p : PMF Z) : (n : ℕ) → ((Fin n → Z) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => atomicExpect p (fun a => atomicIIDExpect p n (fun s => f (Fin.cons a s)))

theorem atomicIIDExpect_bounds (p : PMF Z) (n : ℕ) (f : (Fin n → Z) → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ atomicIIDExpect p n f ∧ atomicIIDExpect p n f ≤ 1 := by
  induction n with
  | zero => exact hf _
  | succ n ih => exact atomicExpect_bounds p _ (fun a => ih _ fun s => hf (Fin.cons a s))

private theorem Law.expect_iid_cons {A : Type*} [Fintype A] {n : ℕ} (p : Law A) (f : (Fin (n+1) → A) → ℝ) :
    (Law.pi (fun _ : Fin (n+1) => p)).expect f =
      p.expect (fun a => (Law.pi (fun _ : Fin n => p)).expect (fun s => f (Fin.cons a s))) := by
  rw [Law.expect_iid_insert p 0, Law.expect_comm]
  simp only [Fin.insertNth_zero']

/-- All bounded iid observables transfer under finite truncation, with error no more
than the sample length times the discarded probability. -/
theorem atomicIIDExpect_truncate_abs (p : PMF Z) (S : Finset Z) (hS : 0 < retainedAtomicMass p S)
    (n : ℕ) (f : (Fin n → Z) → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |atomicIIDExpect p n f -
      (Law.pi (fun _ : Fin n => (atomicTruncate p S hS).law)).expect (fun s => f (fun i => (s i).val))| ≤
      (n : ℝ)*(1-retainedAtomicMass p S) := by
  let q := (atomicTruncate p S hS).law
  let δ := 1-retainedAtomicMass p S
  induction n with
  | zero =>
    have he (s : Fin 0 → ↥S) : (fun i => (s i).val) = (Fin.elim0 : Fin 0 → Z) := funext (fun i => i.elim0)
    simp only [atomicIIDExpect, he, Law.expect_const, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  | succ n ih =>
    let g (a : Z) := atomicIIDExpect p n (fun s => f (Fin.cons a s))
    let g' (a : ↥S) := (Law.pi (fun _ : Fin n => q)).expect (fun s => f (Fin.cons a.val (fun i => (s i).val)))
    have hStep : |atomicExpect p g - q.expect (fun a => g a.val)| ≤ δ :=
      atomicExpect_truncate_abs p S hS g (fun a => atomicIIDExpect_bounds p n _ (fun s => hf (Fin.cons a s)))
    have hDiff (a : ↥S) : |g a.val - g' a| ≤ (n : ℝ)*δ := ih _ (fun s => hf (Fin.cons a.val s))
    have hInner : |q.expect (fun a => g a.val) - q.expect g'| ≤ (n : ℝ)*δ := by
      rw [← Law.expect_sub, abs_le]
      refine ⟨?_, ?_⟩
      · have he := q.expect_mono (fun a => (abs_le.mp (hDiff a)).1)
        simpa only [Law.expect_const] using he
      · have he := q.expect_mono (fun a => (abs_le.mp (hDiff a)).2)
        simpa only [Law.expect_const] using he
    have htotal : |atomicExpect p g - q.expect g'| ≤ δ + (n : ℝ)*δ := by
      have ha := abs_add_le (atomicExpect p g - q.expect (fun a => g a.val)) (q.expect (fun a => g a.val) - q.expect g')
      rw [sub_add_sub_cancel] at ha
      exact ha.trans (add_le_add hStep hInner)
    change |atomicExpect p g - (Law.pi (fun _ : Fin (n+1) => q)).expect (fun s => f (fun i => (s i).val))| ≤ _
    rw [Law.expect_iid_cons]
    have he (a : ↥S) (s : Fin n → ↥S) : (fun i => (@Fin.cons n (fun _ => ↥S) a s i).val) =
        Fin.cons a.val (fun i => (s i).val) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have he' : (q.expect (fun a => (Law.pi (fun _ : Fin n => q)).expect
        (fun s => f (fun i => (@Fin.cons n (fun _ => ↥S) a s i).val)))) = q.expect g' := by
      unfold g'
      apply congrArg q.expect
      funext a
      apply congrArg (Law.pi (fun _ : Fin n => q)).expect
      funext s
      rw [he a s]
    calc
      _ = |atomicExpect p g - q.expect g'| := congrArg (fun x => |atomicExpect p g - x|) he'
      _ ≤ (((n+1 : ℕ) : ℝ))*δ := by push_cast; linarith only [htotal]

end LeanPapers.DirectSums.Risk
