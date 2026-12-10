import A4CHNamedProbabilityGraphBuild

/-! Representation by a genuine countably additive internal graph
on an arbitrary named sigma algebra, including generated Borel families. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem sigmaFamilyValue_ambient {G : B} {X σ : bSet B}
    (h : G ≤ sigmaFamilyValue X σ) : G ≤ X ∈ᴮ σ := by
  have hEmpty := h.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hComp : (⊤ : B) ≤ relativeComplementValue X ∅ X := by
    refine le_inf bSet.subset_self (le_iInf fun x => ?_)
    rw [← deduction,top_inf_eq]
    have he : (x ∈ᴮ (∅ : bSet B)) = ⊥ := le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
    rw [he,compl_bot]
    exact le_inf (imp_top _) (deduction.mp inf_le_left)
  have hc := ((h.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ ∅)).trans (iInf_le _ X)
  exact (le_inf hc (le_inf hEmpty (le_top.trans hComp))).trans bv_imp_elim

set_option maxHeartbeats 2300000 in
/-- Realize any normalized named countably additive mass law as an
actual Boolean-model function graph. Its zero family is determined
internally by the zero-valued pairs in that graph. -/
theorem namedProbabilityGraphOfMass_is_probability {G : B} {X σ : bSet B}
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw G X σ μ)
    (hCount : NamedCountablyAdditiveCutCharge G σ μ) (hOne : G ≤ μ X =ᴮ checkedCut 1) :
    NamedProbabilityCutGraph G X σ (namedProbabilityGraphOfMass G σ μ)
      (namedProbabilityZeroFamily σ (namedProbabilityGraphOfMass G σ μ)) := by
  let graph := namedProbabilityGraphOfMass G σ μ
  have hmem := namedProbabilityGraphOfMass_mem (σ := σ) hμ.congr
  have hAt (U m : bSet B) {D : B} (h : D ≤ bSet.pair U m ∈ᴮ graph) :
      (D ≤ U ∈ᴮ σ) ∧ (D ≤ m =ᴮ μ U) :=
    ⟨(h.trans_eq (hmem U m)).trans (inf_le_left.trans inf_le_right),
      (h.trans_eq (hmem U m)).trans inf_le_right⟩
  have hX : G ≤ X ∈ᴮ σ := sigmaFamilyValue_ambient hμ.sigma
  refine ⟨hμ.sigma,namedProbabilityGraphOfMass_function hμ.congr hμ.typed,hX,?_,?_,?_,?_,?_,?_⟩
  · rw [hmem]
    exact le_inf (le_inf le_rfl hμ.empty_mem) (bSet.bv_symm hμ.empty)
  · rw [hmem]
    exact le_inf (le_inf le_rfl hX) (bSet.bv_symm hOne)
  · intro U m
    let D := G ⊓ (bSet.pair U m ∈ᴮ graph)
    have hr := hAt U m (inf_le_right : D ≤ bSet.pair U m ∈ᴮ graph)
    have hD : D ≤ G ⊓ (U ∈ᴮ σ) := le_inf inf_le_left hr.1
    exact le_inf (bSet.bv_rw'' (bSet.bv_symm hr.2) (hD.trans (hμ.nonnegative U)) bSet.B_ext_subset_right)
      (bSet.bv_rw'' (bSet.bv_symm hr.2) (hD.trans (hμ.bounded U)) bSet.B_ext_subset_left)
  · intro D U V p q r hDG hDis hp hq hr
    have hP := hAt U p hp
    have hQ := hAt V q hq
    have hR := hAt (namedUnion₂ U V) r hr
    have hAdd := (le_inf (le_inf hDG (le_inf hP.1 hQ.1)) hDis).trans (hμ.disjointAdd U V)
    exact bSet.bv_trans (addCut_congr hP.2 hQ.2) (bSet.bv_trans hAdd (bSet.bv_symm hR.2))
  · intro D E r p hDG hDis hp hr
    have hP (n : ℕ) : (D ≤ namedChargePrefix E n ∈ᴮ σ) ∧ (D ≤ p n =ᴮ μ (namedChargePrefix E n)) :=
      hAt (namedChargePrefix E n) (p n) (hp n)
    have hE (n : ℕ) := namedEvent_mem_of_disjoint_prefixes E (hDG.trans hμ.sigma) (fun k => (hP k).1) hDis n
    have ht := hCount.addCountable D E hDG hE hDis
    exact bSet.bv_trans (hAt _ _ hr).2 (bSet.bv_trans ht
      (bSet.bv_symm (countableCutSup_congr_on (fun n => (hP n).2))))
  · intro U m
    let D := G ⊓ (bSet.pair U m ∈ᴮ graph)
    have hr := hAt U m (inf_le_right : D ≤ bSet.pair U m ∈ᴮ graph)
    change D ≤ bihimp (U ∈ᴮ namedProbabilityZeroFamily σ graph) (m =ᴮ checkedCut 0)
    rw [namedProbabilityZeroFamily_mem,hmem]
    apply le_bihimp_iff.mpr
    constructor
    · have hNull : D ⊓ ((U ∈ᴮ σ) ⊓ ((G ⊓ (U ∈ᴮ σ)) ⊓ (checkedCut 0 =ᴮ μ U))) ≤ checkedCut 0 =ᴮ μ U :=
        inf_le_right.trans (inf_le_right.trans inf_le_right)
      exact bSet.bv_trans (inf_le_left.trans hr.2) (bSet.bv_symm hNull)
    · have hZero : D ⊓ (m =ᴮ checkedCut 0) ≤ checkedCut 0 =ᴮ μ U :=
        bSet.bv_trans (bSet.bv_symm inf_le_right) (inf_le_left.trans hr.2)
      exact le_inf (inf_le_left.trans hr.1)
        (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans hr.1)) hZero)

/-- The represented graph actually evaluates the original mass reading
on every measurable band, including mixed event names. -/
theorem namedProbabilityGraphOfMass_lookup {G : B} {X σ : bSet B}
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw G X σ μ) (U : bSet B) :
    G ⊓ (U ∈ᴮ σ) ≤ bSet.pair U (μ U) ∈ᴮ namedProbabilityGraphOfMass G σ μ := by
  rw [namedProbabilityGraphOfMass_mem hμ.congr]
  exact le_inf le_rfl bSet.bv_refl

#print axioms namedProbabilityGraphOfMass_is_probability
#print axioms namedProbabilityGraphOfMass_lookup

end A4CH
