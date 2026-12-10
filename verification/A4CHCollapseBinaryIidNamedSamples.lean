import A4CHCollapseBinaryIidNamedRepeat

/-! The named comparison may use internal natural-valued functions
for both the sample size and the repeat count. The cut tables retain
the literal learning formula, evaluated on the actual count bands. -/

open A4BooleanReal A4Borel A4SectionRisk A4LearningCuts Lattice Fol collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The Boolean value that an actual internal function takes value (k)
at its (n)-th natural-number argument. -/
def namedIidCountBand (g : bSet B) (n k : ℕ) : B :=
  bSet.pair (bSet.of_nat n) (bSet.of_nat k) ∈ᴮ g

theorem namedIidCountBand_total {G : B} {g : bSet B}
    (hg : G ≤ bSet.is_func' bSet.omega bSet.omega g) (n : ℕ) :
    G ≤ ⨆ k, namedIidCountBand g n k := by
  have h := (le_inf ((hg.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n)))
    bSet.of_nat_mem_omega).trans bv_imp_elim
  exact h.trans_eq (omega_indexed_exists (fun k => bSet.pair (bSet.of_nat n) k ∈ᴮ g) bSet.B_ext_pair_mem_right)

/-- Read a count-indexed family of cuts on their actual function-value bands. -/
def namedIidCountCut (g : bSet B) (cuts : ℕ → ℚ → B) (n : ℕ) (q : ℚ) : B :=
  ⨆ k, namedIidCountBand g n k ⊓ cuts k q

/-- Locally the mixed cut is exactly the cut for the model's own value
of the count, even when globally the count is not fixed. -/
theorem namedIidCountCut_eq_on {G D : B} {g : bSet B}
    (hF : G ≤ bSet.is_func g) (hDG : D ≤ G)
    (cuts : ℕ → ℚ → B) (n k : ℕ) (q : ℚ) (hD : D ≤ namedIidCountBand g n k) :
    D ⊓ namedIidCountCut g cuts n q = D ⊓ cuts k q := by
  unfold namedIidCountCut
  rw [inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro m
    by_cases h : m = k
    · subst m
      exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · have he : D ⊓ (namedIidCountBand g n m ⊓ cuts m q) ≤ bSet.of_nat m =ᴮ bSet.of_nat k :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans (hDG.trans hF)) bSet.bv_refl
          (inf_le_right.trans inf_le_left) (inf_le_left.trans hD)
      exact (he.trans_eq (bSet.of_nat_inj' h)).trans bot_le
  · exact le_iSup_of_le k (le_inf inf_le_left (le_inf (inf_le_left.trans hD) inf_le_right))

def namedIidLowerCut (samples : bSet B) (lower : ℕ → ℚ → B) : ℕ → ℚ → B :=
  namedIidCountCut samples lower

def namedIidRepeatedUpperCut (samples repeats : bSet B) (upper : ℕ → ℕ → ℚ → B) :
    ℕ → ℚ → B := fun n q =>
  namedIidCountCut samples (fun k => namedIidCountCut repeats (upper k) n) n q

theorem namedIidRepeatedUpperCut_eq_on {G D : B} {samples repeats : bSet B}
    (hS : G ≤ bSet.is_func samples) (hR : G ≤ bSet.is_func repeats) (hDG : D ≤ G)
    (upper : ℕ → ℕ → ℚ → B) (n k r : ℕ) (q : ℚ)
    (hK : D ≤ namedIidCountBand samples n k) (hR' : D ≤ namedIidCountBand repeats n r) :
    D ⊓ namedIidRepeatedUpperCut samples repeats upper n q = D ⊓ upper k r q :=
  (namedIidCountCut_eq_on hS hDG _ n k q hK).trans (namedIidCountCut_eq_on hR hDG _ n r q hR')

set_option maxHeartbeats 1400000 in
/-- Any verified comparison of the checked-count experiments excludes
the same first-order learning sentence for two named count sequences. -/
theorem booleanNamedSampleRepeatLearningFormula_false {G : B}
    (samples repeats : bSet B)
    (hS : G ≤ bSet.is_func' bSet.omega bSet.omega samples)
    (hR : G ≤ bSet.is_func' bSet.omega bSet.omega repeats)
    (upper : ℕ → ℕ → ℚ → B) (lower : ℕ → ℚ → B)
    (c : ℚ) (hc : 0 < c)
    (hGap : ∀ (n k r : ℕ) (u l : ℚ), u < c * min 1 ((r : ℚ)*l) →
      (G ⊓ namedIidCountBand repeats n r) ⊓ upper k r u ⊓ lower k l ≤ ⊥) :
    let d := booleanNamedRepeatCutRelations (namedIidRepeatedUpperCut samples repeats upper)
      (namedIidLowerCut samples lower) repeats
    G ≤ (boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  exact booleanNamedRepeatLearningFormula_false _ _ repeats c hc fun n r u l h => by
    let U := namedIidRepeatedUpperCut samples repeats upper n u
    let L := namedIidLowerCut samples lower n l
    let E := (G ⊓ namedIidCountBand repeats n r) ⊓ (U ⊓ L)
    change E ≤ ⊥
    have hE : E ≤ ⨆ k, namedIidCountBand samples n k :=
      inf_le_left.trans (inf_le_left.trans (namedIidCountBand_total hS n))
    refine (le_inf le_rfl hE).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    let D := E ⊓ namedIidCountBand samples n k
    have hDG : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hDK : D ≤ namedIidCountBand samples n k := inf_le_right
    have hDR : D ≤ namedIidCountBand repeats n r := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hU : D ≤ upper k r u :=
      ((le_inf le_rfl (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans_eq
        (namedIidRepeatedUpperCut_eq_on (hS.trans inf_le_left) (hR.trans inf_le_left)
          hDG upper n k r u hDK hDR)).trans inf_le_right
    have hL : D ≤ lower k l :=
      ((le_inf le_rfl (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq
        (namedIidCountCut_eq_on (hS.trans inf_le_left) hDG lower n k l hDK)).trans inf_le_right
    exact (le_inf (le_inf (le_inf hDG hDR) hU) hL).trans (hGap n k r u l h)

set_option maxHeartbeats 2000000 in
/-- A shared actual named marginal, with internally varying sample and
repeat functions, refutes the literal asymptotic separation formula
in the collapse model. -/
theorem exists_collapse_binary_iid_named_sample_repeat_false {G : 𝔹_collapse}
    [Nonempty (OmegaScoreIndex 𝔹_collapse)] {X Y H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls)
    (hμ : G ≤ bSet.is_func graph) (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (sampleGraph repeatGraph : CollapseBorelName)
    (hSample : G ≤ bSet.is_func' bSet.omega bSet.omega sampleGraph)
    (hRepeat : G ≤ bSet.is_func' bSet.omega bSet.omega repeatGraph)
    (hPos : G ≤ ⨅ i : CollapseBorelName, (i ∈ᴮ bSet.omega) ⟹
      (bSet.pair i (bSet.of_nat 0) ∈ᴮ repeatGraph)ᶜ)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
      ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
        let upper := namedIidRepeatedUpperCut sampleGraph repeatGraph
          (fun k r u => riskUpperValue (atomicGridNames (L k r).d) (rationalTag u))
        let lower := namedIidLowerCut sampleGraph
          (fun k l => riskLowerValue (atomicGridNames (K k).d) (rationalTag l))
        let d := booleanNamedRepeatCutRelations upper lower repeatGraph
        G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
          (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
            (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  let K (k : ℕ) := Classical.choice (exists_namedIidTrainingRiskLaws μ hμ (namedBinarySubspaceSingletons_measurable hX)
    k (collapseSingleReadouts k X Y H template))
  let L (k r : ℕ) := Classical.choice (exists_namedSplitIidRiskLaws (K k).train (K k).test
    ((K k).trainGraph.function.trans (inf_le_left.trans inf_le_left))
    ((K k).testGraph.function.trans (inf_le_left.trans inf_le_left)) r (collapseProductReadouts r (K k).d template))
  let U (k r : ℕ) (u : ℚ) := riskUpperValue (atomicGridNames (L k r).d) (rationalTag u)
  let W (k : ℕ) (l : ℚ) := riskLowerValue (atomicGridNames (K k).d) (rationalTag l)
  refine ⟨K,L,?_⟩
  apply booleanNamedSampleRepeatLearningFormula_false sampleGraph repeatGraph hSample hRepeat U W (1/8) (by norm_num)
  intro n k r u l h
  by_cases hr : 0 < r
  · exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)) inf_le_right).trans
      (collapse_binary_iid_no_gap hX hY hH hne k r hr template (K k) (L k r) u l h)
  · have hr0 : r = 0 := by omega
    subst r
    have hz : G ≤ (namedIidCountBand repeatGraph n 0)ᶜ :=
      (le_inf (hPos.trans (iInf_le _ (bSet.of_nat n))) bSet.of_nat_mem_omega).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hz)))).trans inf_compl_eq_bot.le

#print axioms namedIidCountBand_total
#print axioms namedIidRepeatedUpperCut_eq_on
#print axioms booleanNamedSampleRepeatLearningFormula_false
#print axioms exists_collapse_binary_iid_named_sample_repeat_false
end A4CH
