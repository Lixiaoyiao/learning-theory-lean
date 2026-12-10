import A4CHNamedTrainingGraphEventOps

/-! Transport the genuine model iid probability to the literal finite
training-function carrier used by the learning sentence. -/

open Lattice A4Borel A4BooleanReal A4CodedNull
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedTrainingGraphBorel (n : ℕ) (X σ : bSet B) : bSet B :=
  let P := bSet.bv_powerset (namedIidTrainingTuple X n)
  bSet.subset.mk (u := P) (fun i =>
    namedTrainingArrayPullback n X (P.func i) ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ)

theorem namedTrainingGraphBorel_mem (n : ℕ) (X σ U : bSet B) :
    (U ∈ᴮ namedTrainingGraphBorel n X σ) =
      (U ∈ᴮ bSet.bv_powerset (namedIidTrainingTuple X n)) ⊓
        (namedTrainingArrayPullback n X U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) :=
  comprehension_mem_value _ _ (bSet.B_ext_term _ _ bSet.B_ext_mem_left
    (fun h => namedTrainingArrayPullback_congr n X h)) U

private theorem namedTrainingGraphComp_eq {D : B} {S U V : bSet B}
    (hV : D ≤ relativeComplementValue S U V) : D ≤ V =ᴮ namedRelativeComplement S U := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ S :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact le_inf hS ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hS : D ⊓ ((z ∈ᴮ S) ⊓ (z ∈ᴮ U)ᶜ) ≤ z ∈ᴮ S := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact (le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

set_option maxHeartbeats 850000 in
theorem namedTrainingGraphBorel_sigma (n : ℕ) (X σ : bSet B) :
    (⊤ : B) ≤ sigmaFamilyValue (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ) := by
  let S := namedIidTrainingTuple X n
  let W := namedTrainingGraphBorel n X σ
  let Z := namedIidCarrier n X
  let R := namedIidCylinderSigma n Z σ
  let P := namedTrainingArrayPullback n X
  have hR : (⊤ : B) ≤ sigmaFamilyValue Z R := namedIidCylinderSigma_sigma _ _ _
  have he (U : bSet B) : (U ∈ᴮ W) = (U ∈ᴮ bSet.bv_powerset S) ⊓ (P U ∈ᴮ R) :=
    namedTrainingGraphBorel_mem n X σ U
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [he ∅]
    exact le_inf (bSet.bv_powerset_spec.mp (namedEvent_subset_of_mem fun z => (bSet.bot_of_mem_empty
      (inf_le_right : (⊤ : B) ⊓ (z ∈ᴮ (∅ : bSet B)) ≤ z ∈ᴮ (∅ : bSet B))).trans bot_le))
      (bSet.mem_congr (bSet.bv_symm (namedTrainingArrayPullback_empty n X)) bSet.bv_refl
        (hR.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  · apply le_iInf
    intro U
    apply le_iInf
    intro V
    rw [← deduction]
    let D := (⊤ : B) ⊓ ((U ∈ᴮ W) ⊓ relativeComplementValue S U V)
    have hV : D ≤ relativeComplementValue S U V := inf_le_right.trans inf_le_right
    have hU : D ≤ P U ∈ᴮ R := ((inf_le_right.trans inf_le_left : D ≤ U ∈ᴮ W).trans_eq (he U)).trans inf_le_right
    have hEq : D ≤ P V =ᴮ namedRelativeComplement Z (P U) :=
      bSet.bv_trans (namedTrainingArrayPullback_congr n X (namedTrainingGraphComp_eq hV))
        (le_top.trans (namedTrainingArrayPullback_relativeComplement n X U))
    rw [he V]
    exact le_inf (bSet.bv_powerset_spec.mp (hV.trans inf_le_left))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedRelativeComplement_sigma (le_top.trans hR) hU))
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction]
    let D := (⊤ : B) ⊓ (bSet.is_func' bSet.omega W f ⊓ seqUnionValue W f U)
    have hF : D ≤ bSet.is_func' bSet.omega W f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue W f U := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hE' (i : ℕ) : D ≤ (E i ∈ᴮ bSet.bv_powerset S) ⊓ (P (E i) ∈ᴮ R) :=
      ((hE i).trans inf_le_left).trans_eq (he _)
    have hUe := namedSeqUnion_lookup E hE hF hU
    have hUS : D ≤ U ⊆ᴮ S := by
      apply namedEvent_subset_of_mem
      intro z
      have hz := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hUe)
        (inf_le_right : D ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
      rw [namedIndexedUnion_mem] at hz
      refine (le_inf inf_le_left hz).trans ?_
      rw [inf_iSup_eq']
      exact iSup_le fun i => bSet.mem_of_mem_subset (inf_le_left.trans (bSet.bv_powerset_spec.mpr
        ((hE' i).trans inf_le_left))) inf_le_right
    have hePU : D ≤ P U =ᴮ namedIndexedUnion (fun i => P (E i)) :=
      bSet.bv_trans (namedTrainingArrayPullback_congr n X hUe)
        (le_top.trans (namedTrainingArrayPullback_indexedUnion n X E))
    rw [he U]
    exact le_inf (bSet.bv_powerset_spec.mp hUS)
      (bSet.mem_congr (bSet.bv_symm hePU) bSet.bv_refl
        (namedIndexedUnion_sigma (fun i => P (E i)) (le_top.trans hR) (fun i => (hE' i).trans inf_le_right)))

set_option maxHeartbeats 1000000 in
theorem namedTrainingGraph_finite {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    NamedFiniteCutLaw G (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
      (ν.mass ∘ namedTrainingArrayPullback n X) := by
  let P := namedTrainingArrayPullback n X
  let W := namedTrainingGraphBorel n X σ
  have hm {D : B} {U : bSet B} (h : D ≤ U ∈ᴮ W) :
      D ≤ P U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ :=
    (h.trans_eq (namedTrainingGraphBorel_mem n X σ U)).trans inf_le_right
  refine ⟨le_top.trans (namedTrainingGraphBorel_sigma n X σ),?_,?_,?_,?_,?_,?_⟩
  · intro U
    exact (le_inf inf_le_left (hm inf_le_right)).trans (ν.finite.typed _)
  · intro U
    exact (le_inf inf_le_left (hm inf_le_right)).trans (ν.finite.nonnegative _)
  · intro U
    exact (le_inf inf_le_left (hm inf_le_right)).trans (ν.finite.bounded _)
  · intro U V
    exact (le_inf inf_le_left (namedTrainingArrayPullback_congr n X inf_le_right)).trans (ν.finite.congr _ _)
  · exact bSet.bv_trans ((le_inf le_rfl (le_top.trans (namedTrainingArrayPullback_empty n X))).trans
      (ν.finite.congr _ _)) ν.finite.empty
  · intro U V
    let D := G ⊓ ((U ∈ᴮ W) ⊓ (V ∈ᴮ W)) ⊓ namedDisjointValue U V
    have hG : D ≤ G := inf_le_left.trans inf_le_left
    have hU : D ≤ P U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ :=
      hm (inf_le_left.trans (inf_le_right.trans inf_le_left))
    have hV : D ≤ P V ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ :=
      hm (inf_le_left.trans (inf_le_right.trans inf_le_right))
    exact bSet.bv_trans
      ((le_inf (le_inf hG (le_inf hU hV)) (namedTrainingArrayPullback_disjoint n X inf_le_right)).trans
        (ν.finite.disjointAdd _ _))
      ((le_inf hG (bSet.bv_symm (le_top.trans (namedTrainingArrayPullback_union₂ n X U V)))).trans (ν.finite.congr _ _))

theorem namedTrainingGraph_countable {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    NamedCountablyAdditiveCutCharge G (namedTrainingGraphBorel n X σ)
      (ν.mass ∘ namedTrainingArrayPullback n X) := by
  apply (namedTrainingGraph_finite ν).toNamedCountablyAdditiveCutCharge
  intro D E hDG hE hD
  let P := namedTrainingArrayPullback n X
  let F : ℕ → bSet B := P ∘ E
  have hF (i : ℕ) : D ≤ F i ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ :=
    ((hE i).trans_eq (namedTrainingGraphBorel_mem n X σ _)).trans inf_le_right
  have hEq {U V : bSet B} (h : D ≤ U =ᴮ V) : D ≤ ν.mass U =ᴮ ν.mass V :=
    (le_inf hDG h).trans (ν.finite.congr _ _)
  have hL : D ≤ ν.mass (P (namedIndexedUnion E)) =ᴮ ν.mass (namedIndexedUnion F) :=
    hEq (le_top.trans (namedTrainingArrayPullback_indexedUnion n X E))
  have hR (i : ℕ) : D ≤ ν.mass (namedChargePrefix F i) =ᴮ ν.mass (P (namedChargePrefix E i)) :=
    hEq (bSet.bv_symm (le_top.trans (namedTrainingArrayPullback_indexedUnion n X (fun j : Fin i => E j.val))))
  exact bSet.bv_trans hL (bSet.bv_trans
    (ν.countable.addCountable D F hDG hF (fun i j h => namedTrainingArrayPullback_disjoint n X (hD i j h)))
    (countableCutSup_congr_on hR))

theorem namedTrainingGraph_one {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    G ≤ ν.mass (namedTrainingArrayPullback n X (namedIidTrainingTuple X n)) =ᴮ checkedCut 1 :=
  bSet.bv_trans ((le_inf le_rfl (le_top.trans (namedTrainingArrayPullback_ambient n X))).trans
    (ν.finite.congr _ _)) ν.one

abbrev namedTrainingGraphMeasure {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    bSet B :=
  namedProbabilityGraphOfMass G (namedTrainingGraphBorel n X σ) (ν.mass ∘ namedTrainingArrayPullback n X)

/-- A genuine normalized iid probability on the paper's graph-layout carrier. -/
def namedTrainingGraphReading {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    NamedProbabilityCutReading G (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
      (namedTrainingGraphMeasure ν) (namedProbabilityZeroFamily (namedTrainingGraphBorel n X σ)
        (namedTrainingGraphMeasure ν)) := by
  let W := namedTrainingGraphBorel n X σ
  let m := ν.mass ∘ namedTrainingArrayPullback n X
  let g := namedTrainingGraphMeasure ν
  let N := namedProbabilityZeroFamily W g
  let hF := namedTrainingGraph_finite ν
  let hC := namedTrainingGraph_countable ν
  let h1 := namedTrainingGraph_one ν
  have hG := namedProbabilityGraphOfMass_is_probability hF hC h1
  exact ⟨m,hF,hC,namedProbabilityGraphOfMass_lookup hF,h1,fun U =>
    (le_inf inf_le_left (namedProbabilityGraphOfMass_lookup hF U)).trans (hG.null_iff U (m U))⟩

theorem namedTrainingGraphReading_is_probability {G : B} {n : ℕ} {X σ g N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N) :
    NamedProbabilityCutGraph G (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
      (namedTrainingGraphMeasure ν) (namedProbabilityZeroFamily (namedTrainingGraphBorel n X σ)
        (namedTrainingGraphMeasure ν)) :=
  namedProbabilityGraphOfMass_is_probability (namedTrainingGraph_finite ν) (namedTrainingGraph_countable ν)
    (namedTrainingGraph_one ν)

#print axioms namedTrainingGraphBorel_sigma
#print axioms namedTrainingGraphReading_is_probability
end A4CH
