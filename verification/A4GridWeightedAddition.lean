import A4NamedProbabilitySections

/-! The model's weighted-addition graph for the probability-grid recurrence. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4SectionRisk

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)
private abbrev Reading (I : Type) := {f : Sample I → ℝ // Measurable f}

private def readingCut {I : Type} (p : Reading I) : Name I :=
  measurableRationalCutName p.val p.property

private def weightedReading {I : Type} (m j : ℕ) (p u : Reading I) : Reading I :=
  ⟨fun ω => u.val ω + ((j : ℝ) / (m : ℝ)) * p.val ω, u.property.add (measurable_const.mul p.property)⟩

private def weightEntry {I : Type} (m j : ℕ) (p u : Name I) : Name I :=
  bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))

private abbrev Entry (I : Type) := ℕ × ℕ × Reading I × Reading I

private def gridKey {I : Type} (a : Entry I) : Name I :=
  weightEntry a.1 a.2.1 (readingCut a.2.2.1) (readingCut a.2.2.2)

private def gridOutput {I : Type} (a : Entry I) : Name I :=
  readingCut (weightedReading a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- An actual named graph for `(m,(j,(p,u))) ↦ u + (j/m)p`. -/
def gridWeightedAdditionGraph (I : Type) : Name I :=
  bSet.check'' (fun a : Entry I => bSet.pair (gridKey a) (gridOutput a))

private theorem weightedReading_eq {I : Type} {Γ : Algebra I} (m j : ℕ) (p₁ u₁ p₂ u₂ : Reading I)
    (hp : Γ ≤ readingCut p₁ =ᴮ readingCut p₂) (hu : Γ ≤ readingCut u₁ =ᴮ readingCut u₂) :
    Γ ≤ readingCut (weightedReading m j p₁ u₁) =ᴮ readingCut (weightedReading m j p₂ u₂) := by
  obtain ⟨S,hS,hRep⟩ := Γ.property
  have he : (ofSet S hS : Algebra I) = Γ := Subtype.ext hRep
  have hp' := (ofSet_le_iff (μ := randomRealProductMeasure I) hS
    (measurableSet_eq_fun p₁.property p₂.property)).mp
      (he.le.trans (hp.trans (measurableRationalCutName_eq_le _ _ p₁.property p₂.property)))
  have hu' := (ofSet_le_iff (μ := randomRealProductMeasure I) hS
    (measurableSet_eq_fun u₁.property u₂.property)).mp
      (he.le.trans (hu.trans (measurableRationalCutName_eq_le _ _ u₁.property u₂.property)))
  rw [← he]
  apply A4Probability.measuredCut_eq_of_ae_on
  filter_upwards [hp',hu'] with ω hpω huω hω
  change u₁.val ω + ((j : ℝ) / (m : ℝ)) * p₁.val ω =
    u₂.val ω + ((j : ℝ) / (m : ℝ)) * p₂.val ω
  rw [hpω hω,huω hω]

private theorem gridOutput_congr {I : Type} {Γ : Algebra I} (a b : Entry I)
    (hKey : Γ ≤ gridKey a =ᴮ gridKey b) : Γ ≤ gridOutput a =ᴮ gridOutput b := by
  obtain ⟨m₁,j₁,p₁,u₁⟩ := a
  obtain ⟨m₂,j₂,p₂,u₂⟩ := b
  unfold gridKey weightEntry at hKey
  obtain ⟨hm,hRest⟩ := bSet.pair_eq_pair_iff.mp hKey
  obtain ⟨hj,hArgs⟩ := bSet.pair_eq_pair_iff.mp hRest
  obtain ⟨hp,hu⟩ := bSet.pair_eq_pair_iff.mp hArgs
  by_cases h : m₁ = m₂
  · subst m₂
    by_cases hk : j₁ = j₂
    · subst j₂
      exact weightedReading_eq m₁ j₁ p₁ u₁ p₂ u₂ hp hu
    · exact (hj.trans_eq (bSet.of_nat_inj' hk)).trans bot_le
  · exact (hm.trans_eq (bSet.of_nat_inj' h)).trans bot_le

private theorem gridWeightedAdditionGraph_mem_iff {I : Type} (x y : Name I) :
    (bSet.pair x y ∈ᴮ gridWeightedAdditionGraph I) =
      ⨆ a : Entry I, (bSet.pair x y =ᴮ bSet.pair (gridKey a) (gridOutput a)) := by
  rw [bSet.mem_unfold]
  change (⨆ a : Entry I, (⊤ : Algebra I) ⊓ (bSet.pair x y =ᴮ bSet.pair (gridKey a) (gridOutput a))) = _
  simp only [top_inf_eq]

/-- The recurrence has a unique result under each Boolean condition. -/
theorem gridWeightedAdditionGraph_is_func (I : Type) :
    (⊤ : Algebra I) ≤ bSet.is_func (gridWeightedAdditionGraph I) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro x'
  apply le_iInf
  intro y
  apply le_iInf
  intro y'
  rw [← deduction,top_inf_eq,← deduction]
  simp only [gridWeightedAdditionGraph_mem_iff]
  rw [iSup_inf_eq',iSup_inf_eq']
  apply iSup_le
  intro a
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro b
  have ha := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_left :
    ((bSet.pair x y =ᴮ bSet.pair (gridKey a) (gridOutput a)) ⊓
      (bSet.pair x' y' =ᴮ bSet.pair (gridKey b) (gridOutput b))) ⊓ (x =ᴮ x') ≤ _)
  have hb := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_right :
    ((bSet.pair x y =ᴮ bSet.pair (gridKey a) (gridOutput a)) ⊓
      (bSet.pair x' y' =ᴮ bSet.pair (gridKey b) (gridOutput b))) ⊓ (x =ᴮ x') ≤ _)
  exact bSet.bv_trans ha.2 (bSet.bv_trans
    (gridOutput_congr a b (bSet.bv_trans (bSet.bv_symm ha.1) (bSet.bv_trans inf_le_right hb.1)))
    (bSet.bv_symm hb.2))

/-- The actual recurrence step on two measurable named real inputs. -/
theorem gridWeightedAdditionGraph_mem {I : Type} (m j : ℕ) (p u : Sample I → ℝ)
    (hp : Measurable p) (hu : Measurable u) :
    (⊤ : Algebra I) ≤ bSet.pair
      (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j)
        (bSet.pair (measurableRationalCutName p hp) (measurableRationalCutName u hu))))
      (measurableRationalCutName (fun ω => u ω + ((j : ℝ) / (m : ℝ)) * p ω)
        (hu.add (measurable_const.mul hp))) ∈ᴮ gridWeightedAdditionGraph I :=
  bSet.mem_mk' (gridWeightedAdditionGraph I) (m,j,⟨p,hp⟩,⟨u,hu⟩)

#print axioms gridWeightedAdditionGraph_is_func
#print axioms gridWeightedAdditionGraph_mem

end A4SectionRisk
