import LeanPapers.DirectSums.Risk.FiniteSupportLocal
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.Indicator

/-! A uniform learner over all finitely supported labeled laws, without access
to the support of the law generating its sample. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private abbrev CompactifiedRule (X Y : Type*) (n : ℕ) := LabeledSample X Y n → X → OnePoint Y

private def compactifiedExpectedLoss {X Y : Type*} {n : ℕ} (p : FiniteAtomLaw (X × Y))
    (A : CompactifiedRule X Y n) : ℝ :=
  (Law.pi (fun _ : Fin n => p.law)).expect (fun s =>
    p.law.expect (fun z => error (A (fun i => (s i).val) z.val.1) (OnePoint.some z.val.2)))

private theorem continuous_onePointError {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    Continuous (fun a : OnePoint Y => error a (OnePoint.some y)) := by
  have hopen : IsOpen ({OnePoint.some y} : Set (OnePoint Y)) := by
    simpa only [Set.image_singleton] using OnePoint.isOpenMap_coe {y} (isOpen_discrete _)
  have hclopen : IsClopen ({OnePoint.some y} : Set (OnePoint Y)) := ⟨isClosed_singleton,hopen⟩
  have he : (fun a : OnePoint Y => error a (OnePoint.some y)) =
      ({OnePoint.some y}ᶜ : Set (OnePoint Y)).indicator (fun _ => (1 : ℝ)) := by
    funext a
    by_cases ha : a = OnePoint.some y <;> simp [error,ha]
  rw [he]
  exact hclopen.compl.continuous_indicator continuous_const

private theorem continuous_compactifiedExpectedLoss {X Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {n : ℕ} (p : FiniteAtomLaw (X × Y)) : Continuous (compactifiedExpectedLoss (n := n) p) := by
  unfold compactifiedExpectedLoss
  simp only [Law.expect]
  apply continuous_finset_sum _
  intro s _
  apply continuous_const.mul
  apply continuous_finset_sum _
  intro z _
  have heval : Continuous (fun A : CompactifiedRule X Y n => A (fun i => (s i).val) z.val.1) :=
    (continuous_apply z.val.1).comp (continuous_apply (fun i : Fin n => (s i).val))
  exact continuous_const.mul ((continuous_onePointError z.val.2).comp heval)

private theorem coe_compactifiedExpectedLoss {X Y : Type*} {n : ℕ} (p : FiniteAtomLaw (X × Y))
    (A : Learner X Y n) : compactifiedExpectedLoss p (fun s x => OnePoint.some (A s x)) = p.expectedLoss A := by
  unfold compactifiedExpectedLoss FiniteAtomLaw.expectedLoss FiniteAtomLaw.populationLoss
  apply congrArg (Law.pi fun _ : Fin n => p.law).expect
  funext s
  apply congrArg p.law.expect
  funext z
  simp only [error, OnePoint.coe_eq_coe]

private theorem decode_compactifiedExpectedLoss {X Y : Type*} {n : ℕ} (p : FiniteAtomLaw (X × Y))
    (A : CompactifiedRule X Y n) (fallback : Y) :
    p.expectedLoss (fun s x => (A s x).elim fallback id) ≤ compactifiedExpectedLoss p A := by
  unfold compactifiedExpectedLoss FiniteAtomLaw.expectedLoss FiniteAtomLaw.populationLoss
  apply (Law.pi _).expect_mono
  intro s
  apply p.law.expect_mono
  intro z
  change error ((A (fun i => (s i).val) z.val.1).elim fallback id) z.val.2 ≤
    error (A (fun i => (s i).val) z.val.1) (OnePoint.some z.val.2)
  cases A (fun i => (s i).val) z.val.1 with
  | infty => simpa [error] using error_le_one fallback z.val.2
  | coe y => by_cases hy : y = z.val.2 <;> simp [error, hy]

/-- One deterministic rule works against every finitely supported distribution on an
arbitrary input and label type. The rule sees the labeled sample and test input only. -/
theorem exists_deterministic_finiteSupport_agnosticUpper {X Y : Type*} [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d)
    (hN : natarajanAtMost H v) (hv : 0 < v) (hn : 0 < n) :
    ∃ A : Learner X Y n, ∀ (p : FiniteAtomLaw (X × Y)), p.agnosticExcess H A ≤
      finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := discreteTopology_bot Y
  let B := finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ)
  let constraints (a : FiniteAtomLaw (X × Y) × ↥H) : Set (CompactifiedRule X Y n) :=
    {A | compactifiedExpectedLoss a.1 A ≤ a.1.populationLoss a.2.val + B}
  have hclosed (a : FiniteAtomLaw (X × Y) × ↥H) : IsClosed (constraints a) :=
    isClosed_le (continuous_compactifiedExpectedLoss a.1) continuous_const
  have hfinite (S : Finset (FiniteAtomLaw (X × Y) × ↥H)) : (⋂ a ∈ S, constraints a).Nonempty := by
    obtain ⟨A, hA⟩ := exists_learner_finiteAtomLaw_family hH hd hD hN hv hn (S.image Prod.fst)
    refine ⟨fun s x => OnePoint.some (A s x), ?_⟩
    simp only [Set.mem_iInter]
    intro a ha
    change compactifiedExpectedLoss a.1 (fun s x => OnePoint.some (A s x)) ≤ _
    rw [coe_compactifiedExpectedLoss]
    exact hA a.1 (Finset.mem_image_of_mem _ ha) a.2.val a.2.property
  obtain ⟨A, hA⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  let fallback := Classical.choice ‹Nonempty Y›
  refine ⟨fun s x => (A s x).elim fallback id, fun p => ?_⟩
  have hle : p.expectedLoss (fun s x => (A s x).elim fallback id) - B ≤ sInf (p.populationLoss '' H) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨h,hh,rfl⟩
    have he := Set.mem_iInter.mp hA (p,⟨h,hh⟩)
    change compactifiedExpectedLoss p A ≤ p.populationLoss h + B at he
    exact sub_le_iff_le_add.mpr ((decode_compactifiedExpectedLoss p A fallback).trans he)
  unfold FiniteAtomLaw.agnosticExcess
  linarith only [hle]

end LeanPapers.DirectSums.Risk
