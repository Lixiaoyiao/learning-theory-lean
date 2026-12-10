import LeanPapers.DirectSums.Risk.OneInclusion
import LeanPapers.DirectSums.Risk.Insertion
import LeanPapers.DirectSums.Risk.CoverConflicts

/-! Realizable prediction for binary partial classes, the weak-learner input to approximate disambiguation. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Partial VC shattering requires every prescribed label to be defined. -/
def partialVCAtMost {X : Type*} (F : Set (X → Option Bool)) (d : ℕ) : Prop :=
  ∀ m (x : Fin m → X), (∀ s : Fin m → Bool, ∃ f ∈ F, ∀ i, f (x i) = some (s i)) → m ≤ d

/-- The fully defined traces on a support, uniformly completed by `false` outside it. -/
def partialCompletedOn {X : Type*} (F : Set (X → Option Bool)) (S : Finset X) : Set (X → Bool) :=
  {f | (∀ x ∉ S, f x = false) ∧ ∃ g ∈ F, ∀ x ∈ S, g x = some (f x)}

/-- Every Boolean rank-one pseudocube contains the whole Boolean cube. -/
theorem bool_pseudocube_all_rows {I : Type*} [Fintype I] {C : Finset (I → Bool)}
    (hC : DS.Cube 1 C) (b : I → Bool) : b ∈ C := by
  have hset (T : Finset I) : ∃ a ∈ C, ∀ i ∈ T, a i = b i := by
    induction T using Finset.induction_on with
    | empty => obtain ⟨a, ha⟩ := hC.nonempty; exact ⟨a, ha, by simp⟩
    | insert i T hi ih =>
      obtain ⟨a, ha, haT⟩ := ih
      obtain ⟨e, he, hf⟩ := hC.fiber a ha i
      have hdiff : e 0 i ≠ e 1 i := by
        intro h
        have hh : DS.SameOff i (e 0) (e 1) := fun j hj => ((hf 0).2 j hj).trans ((hf 1).2 j hj).symm
        exact (by decide : (0 : Fin 2) ≠ 1) (he (DS.eq_of_sameOff_of_eq hh h))
      have hc : e 0 i = b i ∨ e 1 i = b i := by
        cases h₀ : e 0 i <;> cases h₁ : e 1 i <;> cases hb : b i <;> simp_all
      obtain ⟨k, hki⟩ : ∃ k : Fin 2, e k i = b i := hc.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
      refine ⟨e k, (hf k).1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hki
      · exact ((hf k).2 j (fun h => hi (h ▸ hj))).trans (haT j hj)
  obtain ⟨a, ha, hb⟩ := hset Finset.univ
  exact (funext fun i => hb i (Finset.mem_univ i)) ▸ ha

/-- Fully defined traces of a binary partial VC class inherit a bound on their ordinary
DS dimension. Thus the same one-inclusion theorem applies to each sample support. -/
theorem partialCompletedOn_dsAtMost {X : Type*} {F : Set (X → Option Bool)} {d : ℕ}
    (hF : partialVCAtMost F d) (S : Finset X) : DS.AtMost (partialCompletedOn F S) 1 d := by
  intro m hm
  obtain ⟨x, C, hC, hreal⟩ := hm
  have hx (i : Fin m) : x i ∈ S := by
    obtain ⟨f, hf, hfit⟩ := hreal (fun _ => true) (bool_pseudocube_all_rows hC _)
    by_contra hn
    exact (by decide : true ≠ false) ((hfit i).trans (hf.1 (x i) hn))
  apply hF m x
  intro b
  obtain ⟨f, hf, hfit⟩ := hreal b (bool_pseudocube_all_rows hC b)
  obtain ⟨g, hg, hgf⟩ := hf.2
  exact ⟨g, hg, fun i => (hgf (x i) (hx i)).trans (congrArg some (hfit i).symm)⟩

/-- A single partial-class one-inclusion learner attains the realizable expected error
bound whenever the fixed target is defined on the data distribution's support. -/
theorem exists_partialVC_realizableLearner_invariant {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d : ℕ} (hF : partialVCAtMost F d) (n : ℕ) :
    ∃ A : Learner X Bool n, sampleSupportInvariant A ∧ ∀ (p : Law X) (f : X → Option Bool), f ∈ F →
      (∀ x, 0 < p.mass x → (f x).isSome) →
      realizableLoss p (fun x => (f x).getD false) A ≤ (d : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨A, hInvariant, hA⟩ := exists_indexed_leaveOneOut_learner_invariant (partialCompletedOn_dsAtMost hF) n
  refine ⟨A, hInvariant, fun p f hf hd => ?_⟩
  let g (x : X) := (f x).getD false
  let Q := Law.pi (fun _ : Fin (n + 1) => p)
  have hpoint (xs : Fin (n + 1) → X) (hp : 0 < Q.mass xs) :
      (∑ i, error (A (omitExample xs g i) (xs i)) (g (xs i))) ≤ (d : ℝ) := by
    let S := Finset.univ.image xs
    let t (x : X) := if x ∈ S then g x else false
    have ht (i : Fin (n + 1)) : t (xs i) = g (xs i) :=
      if_pos (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hmem : t ∈ partialCompletedOn F S := by
      refine ⟨fun x hx => if_neg hx, f, hf, ?_⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [ht]
      have hpos : 0 < p.mass (xs i) := by
        by_contra! hn
        have hz := le_antisymm hn (p.mass_nonneg _)
        have he : Q.mass xs = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
        exact hp.ne' he
      have hdef := hd (xs i) hpos
      cases he : f (xs i) <;> simp_all [g]
    have ho (i : Fin (n + 1)) : omitExample xs t i = omitExample xs g i := by
      funext j
      simp only [omitExample, ht]
    have he := hA xs t hmem
    simpa only [ho, ht] using he
  have he := Q.expect_mono_of_mass_pos hpoint
  rw [Law.expect_sum, Law.expect_const] at he
  have hcoord (i : Fin (n + 1)) : Q.expect (fun xs => error (A (omitExample xs g i) (xs i)) (g (xs i))) =
      realizableLoss p g A := expected_omit_loss p g A i
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at he
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  simpa only [g, mul_comm] using he

theorem exists_partialVC_realizableLearner {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d : ℕ} (hF : partialVCAtMost F d) (n : ℕ) :
    ∃ A : Learner X Bool n, ∀ (p : Law X) (f : X → Option Bool), f ∈ F →
      (∀ x, 0 < p.mass x → (f x).isSome) →
      realizableLoss p (fun x => (f x).getD false) A ≤ (d : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨A, _, hA⟩ := exists_partialVC_realizableLearner_invariant hF n
  exact ⟨A, hA⟩

end LeanPapers.DirectSums.Risk
