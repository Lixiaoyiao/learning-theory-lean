import A4CHNamedProductMeasure

/-! The actual named product measure is countably additive by monotone
convergence of the chosen measurable test-section scores. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
namespace NamedProductScoreChoice

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ D : B} {S X σ τ tm tn vm vn : bSet B}
variable (μ : NamedProbabilityCutReading Γ S σ tm tn) (ν : NamedProbabilityCutReading Γ X τ vm vn)
variable (Q : NamedProductScoreChoice Γ S X σ τ ν.mass)

set_option maxHeartbeats 2100000 in
theorem mass_countable_add (E : ℕ → bSet B) (hD : D ≤ Γ)
    (hE : ∀ n, D ≤ E n ∈ᴮ namedProductBorel S X σ τ)
    (hDis : ∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j)) :
    D ≤ Q.mass μ.mass (namedIndexedUnion E) =ᴮ
      countableCutSup (fun n => Q.mass μ.mass (namedChargePrefix E n)) := by
  let P := namedChargePrefix E
  let W := namedIndexedUnion E
  have hσ : D ≤ sigmaFamilyValue (bSet.prod S X) (namedProductBorel S X σ τ) :=
    le_top.trans (generatedBorelName_sigmaFamily _ _)
  have hP (n : ℕ) : D ≤ P n ∈ᴮ namedProductBorel S X σ τ := namedChargePrefix_sigma E n hσ hE
  have hW : D ≤ W ∈ᴮ namedProductBorel S X σ τ := namedIndexedUnion_sigma E hσ hE
  let f (n : ℕ) := (Q.score (P n)).on (le_inf hD (hP n))
  let g := NamedUnitTrainingScore.countableSup f (hD.trans μ.finite.sigma)
  let h := (Q.score W).on (le_inf hD hW)
  have hMeas (U : bSet B) (hU : D ≤ U ∈ᴮ namedProductBorel S X σ τ) (s : bSet B) :
      D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s ∈ᴮ τ :=
    namedProductBorel_testSection_measurable (inf_le_left.trans (hD.trans μ.finite.sigma))
      (inf_le_left.trans (hD.trans ν.finite.sigma)) (inf_le_left.trans hU) inf_le_right
  have hMono (i j : ℕ) (hij : i ≤ j) (s : bSet B) :
      D ⊓ (s ∈ᴮ S) ≤ (f i).value s ⊆ᴮ (f j).value s := by
    have hSub : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X (P i) s ⊆ᴮ namedRelationSection X (P j) s :=
      namedRelationSection_mono X s (namedChargePrefix_mono E hij)
    have hν := ν.countable.mono_of_subset (inf_le_left.trans hD)
      (hMeas (P i) (hP i) s) (hMeas (P j) (hP j) s) hSub
    exact bSet.bv_rw'' (bSet.bv_symm (Q.score_value_on (P j) hD (hP j) s))
      (bSet.bv_rw'' (bSet.bv_symm (Q.score_value_on (P i) hD (hP i) s)) hν bSet.B_ext_subset_left)
      bSet.B_ext_subset_right
  have hEq (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ g.value s =ᴮ h.value s := by
    let A := D ⊓ (s ∈ᴮ S)
    let E' (n : ℕ) := namedRelationSection X (E n) s
    let prefixSection (n : ℕ) := namedRelationSection X (P n) s
    let W' := namedRelationSection X W s
    have hAG : A ≤ Γ := inf_le_left.trans hD
    have hDis' (i j : ℕ) (hij : i ≠ j) : A ≤ namedDisjointValue (E' i) (E' j) :=
      namedRelationSection_disjoint X s (inf_le_left.trans (hDis i j hij))
    have hAdd : A ≤ ν.mass (namedIndexedUnion E') =ᴮ countableCutSup (fun n => ν.mass (namedChargePrefix E' n)) :=
      ν.countable.addCountable A E' hAG (fun n => hMeas (E n) (hE n) s) hDis'
    have hUnion : A ≤ ν.mass W' =ᴮ ν.mass (namedIndexedUnion E') :=
      (le_inf hAG (le_top.trans (namedRelationSection_indexedUnion X s E))).trans (ν.finite.congr _ _)
    have hPrefix (n : ℕ) : A ≤ ν.mass (prefixSection n) =ᴮ ν.mass (namedChargePrefix E' n) :=
      (le_inf hAG (le_top.trans (namedRelationSection_indexedUnion X s (fun i : Fin n => E i.val)))).trans
        (ν.finite.congr _ _)
    have hCount : A ≤ countableCutSup (fun n => ν.mass (prefixSection n)) =ᴮ ν.mass W' :=
      bSet.bv_trans (countableCutSup_congr_on hPrefix) (bSet.bv_trans (bSet.bv_symm hAdd) (bSet.bv_symm hUnion))
    exact bSet.bv_trans (countableCutSup_congr_on (fun n => Q.score_value_on (P n) hD (hP n) s))
      (bSet.bv_trans hCount (bSet.bv_symm (Q.score_value_on W hD hW s)))
  have hInt : D ≤ g.namedIntegral μ.mass =ᴮ h.namedIntegral μ.mass :=
    g.namedIntegral_congr_on h le_rfl le_rfl hD μ.finite hEq
  have hSup : D ≤ g.namedIntegral μ.mass =ᴮ countableCutSup (fun n => (f n).namedIntegral μ.mass) :=
    NamedUnitTrainingScore.namedIntegral_countableSup f (μ.on hD).countable (hD.trans μ.finite.sigma) hMono
  have hMeasures : D ≤ countableCutSup (fun n => (f n).namedIntegral μ.mass) =ᴮ
      countableCutSup (fun n => Q.mass μ.mass (P n)) :=
    countableCutSup_congr_on (fun n => bSet.bv_symm (Q.mass_of_measurable μ.mass (P n) (hP n)))
  exact bSet.bv_trans (Q.mass_of_measurable μ.mass W hW)
    (bSet.bv_trans (bSet.bv_symm hInt) (bSet.bv_trans hSup hMeasures))

theorem countable :
    NamedCountablyAdditiveCutCharge Γ (namedProductBorel S X σ τ) (Q.mass μ.mass) :=
  (Q.finite μ ν).toNamedCountablyAdditiveCutCharge
    (fun _A E hA hE hDis => Q.mass_countable_add μ ν E hA hE hDis)

theorem probabilityGraph :
    NamedProbabilityCutGraph Γ (bSet.prod S X) (namedProductBorel S X σ τ)
      (namedProbabilityGraphOfMass Γ (namedProductBorel S X σ τ) (Q.mass μ.mass))
      (namedProbabilityZeroFamily (namedProductBorel S X σ τ)
        (namedProbabilityGraphOfMass Γ (namedProductBorel S X σ τ) (Q.mass μ.mass))) :=
  namedProbabilityGraphOfMass_is_probability (Q.finite μ ν) (Q.countable μ ν) (Q.mass_one μ ν)

/-- The constructed internal probability graph, read by the same
product integral which defined it. -/
def reading :
    NamedProbabilityCutReading Γ (bSet.prod S X) (namedProductBorel S X σ τ)
      (namedProbabilityGraphOfMass Γ (namedProductBorel S X σ τ) (Q.mass μ.mass))
      (namedProbabilityZeroFamily (namedProductBorel S X σ τ)
        (namedProbabilityGraphOfMass Γ (namedProductBorel S X σ τ) (Q.mass μ.mass))) where
  mass := Q.mass μ.mass
  finite := Q.finite μ ν
  countable := Q.countable μ ν
  lookup := namedProbabilityGraphOfMass_lookup (Q.finite μ ν)
  one := Q.mass_one μ ν
  null_iff U :=
    (le_inf inf_le_left (namedProbabilityGraphOfMass_lookup (Q.finite μ ν) U)).trans
      ((Q.probabilityGraph μ ν).null_iff U (Q.mass μ.mass U))

#print axioms mass_countable_add
#print axioms probabilityGraph
#print axioms reading

end NamedProductScoreChoice
end A4CH
