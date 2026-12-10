import LeanPapers.DirectSums.Risk.MeasurableMenuForward
import LeanPapers.DirectSums.Risk.PAC
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite measurable kernel for uniform test insertion, with a decoder
on the product of insertion indices and label slots. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {R X Y A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y]

private def insertedInput {n : ℕ} (s : LabeledSample X Y n) (x : X) (i : Fin (n+1)) :
    Fin (n+1) → X := Fin.insertNth (α := fun _ : Fin (n+1) => X) i x (fun j => (s j).1)

private def insertedVisible {n : ℕ} (default : Y) (s : LabeledSample X Y n) (i : Fin (n+1)) :
    Fin (n+1) → Y := Fin.insertNth (α := fun _ : Fin (n+1) => Y) i default (fun j => (s j).2)

private theorem measurable_insertedInput {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun q : LabeledSample X Y n × X => insertedInput q.1 q.2 i) := by
  apply measurable_pi_iff.mpr
  refine i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩
  · simpa only [insertedInput,Fin.insertNth_apply_same] using
      (measurable_snd : Measurable (Prod.snd : LabeledSample X Y n × X → X))
  · simpa only [insertedInput,Fin.insertNth_apply_succAbove] using
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst) :
        Measurable (fun q : LabeledSample X Y n × X => (q.1 j).1))

private theorem measurable_insertedVisible {n : ℕ} (default : Y) (i : Fin (n+1)) :
    Measurable (fun s : LabeledSample X Y n => insertedVisible default s i) := by
  apply measurable_pi_iff.mpr
  refine i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩
  · simp only [insertedVisible,Fin.insertNth_apply_same]
    exact measurable_const
  · simpa only [insertedVisible,Fin.insertNth_apply_succAbove] using
      (measurable_snd.comp (measurable_pi_apply j) : Measurable (fun s : LabeledSample X Y n => (s j).2))

private def insertionMix {n : ℕ} (P : Fin (n+1) → Law A) : Law (Fin (n+1) × A) :=
  ⟨fun p => ((n : ℝ)+1)⁻¹ * (P p.1).mass p.2,
    fun _ => mul_nonneg (by positivity) (Law.mass_nonneg _ _),by
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin (n+1), ∑ a : A, ((n : ℝ)+1)⁻¹ * (P i).mass a) = 1
    have hSum (i : Fin (n+1)) : (∑ a : A, ((n : ℝ)+1)⁻¹ * (P i).mass a) = ((n : ℝ)+1)⁻¹ := by
      rw [← Finset.mul_sum,(P i).sum_mass,mul_one]
    simp only [hSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    exact mul_inv_cancel₀ (by positivity)⟩

/-- Decode a pair of insertion index and finite prediction slot. -/
def forwardInsertionLabels {n : ℕ} (labels : R → (Fin (n+1) → X) → Fin (n+1) → A → Y)
    (q : R × (LabeledSample X Y n × X)) (p : Fin (n+1) × A) : Y :=
  labels q.1 (insertedInput q.2.1 q.2.2 p.1) p.1 p.2

/-- The finite score kernel obtained by uniform test insertion. A placeholder
label is supplied only at the test index. -/
def forwardInsertionLaw {n : ℕ} (default : Y)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (q : R × (LabeledSample X Y n × X)) : Law (Fin (n+1) × A) :=
  insertionMix (fun i => P q.1 (insertedInput q.2.1 q.2.2 i) (insertedVisible default q.2.1 i) i)

omit [Fintype A] [Nonempty A] in
theorem measurable_forwardInsertionLabels {n : ℕ} (labels : R → (Fin (n+1) → X) → Fin (n+1) → A → Y)
    (h : ∀ i a, Measurable (fun q : R × (Fin (n+1) → X) => labels q.1 q.2 i a))
    (p : Fin (n+1) × A) : Measurable (fun q => forwardInsertionLabels labels q p) :=
  (h p.1 p.2).comp (measurable_fst.prodMk ((measurable_insertedInput p.1).comp measurable_snd))

omit [Nonempty A] in
theorem measurable_forwardInsertionLaw_mass {n : ℕ} (default : Y)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (h : ∀ i a, Measurable (fun q : R × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a)) (p : Fin (n+1) × A) :
    Measurable (fun q => (forwardInsertionLaw default P q).mass p) :=
  measurable_const.mul ((h p.1 p.2).comp (measurable_fst.prodMk
    (((measurable_insertedInput p.1).comp measurable_snd).prodMk
      ((measurable_insertedVisible default p.1).comp (measurable_fst.comp measurable_snd)))))

omit [Nonempty A] [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y] in
/-- The decoded test probability is the average of the decoded probabilities
of the individual insertion rules, with no collision loss for duplicate slots. -/
theorem decodedMenuMass_forwardInsertion {n : ℕ} (default : Y)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (labels : R → (Fin (n+1) → X) → Fin (n+1) → A → Y)
    (q : R × (LabeledSample X Y n × X)) (y : Y) :
    decodedMenuMass (forwardInsertionLabels labels q) (forwardInsertionLaw default P q) y =
      ((n : ℝ)+1)⁻¹ * ∑ i, decodedMenuMass (labels q.1 (insertedInput q.2.1 q.2.2 i) i)
        (P q.1 (insertedInput q.2.1 q.2.2 i) (insertedVisible default q.2.1 i) i) y := by
  unfold decodedMenuMass forwardInsertionLabels forwardInsertionLaw insertionMix
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all

end LeanPapers.DirectSums.Risk
