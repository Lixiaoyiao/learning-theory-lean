import A4CHCountableTranscriptJointSuccess
import A4CHFiberChoice

/-! A single named table of per-transcript classifiers yields an
actual functional learner on all manuscript decision keys. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def transcriptTableValue (T q y : bSet B) : B :=
  ⨆ z : bSet B, ⨆ a : bSet B, ⨆ f : bSet B,
    ((q =ᴮ bSet.pair z a) ⊓ (bSet.pair a f ∈ᴮ T)) ⊓ (bSet.pair z y ∈ᴮ f)

def namedTranscriptTableLift (d : ModelRiskCutNames B) (T : bSet B) : bSet B :=
  namedPairRelation (modelDecisionDomain d) d.labelCarrier (transcriptTableValue T)

theorem namedTranscriptTableLift_pair (d : ModelRiskCutNames B) (T q y : bSet B) :
    (bSet.pair q y ∈ᴮ namedTranscriptTableLift d T) =
      ((q ∈ᴮ modelDecisionDomain d) ⊓ (y ∈ᴮ d.labelCarrier)) ⊓ transcriptTableValue T q y := by
  unfold namedTranscriptTableLift
  apply namedPairRelation_mem
  · exact fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)
        bSet.B_ext_const)))
  · exact fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))

theorem namedTranscriptTableLift_lookup {Γ : B} (d : ModelRiskCutNames B) {T q z a y f : bSet B}
    (hT : Γ ≤ bSet.is_func T) (hKey : Γ ≤ q =ᴮ bSet.pair z a)
    (hq : Γ ≤ q ∈ᴮ modelDecisionDomain d) (hy : Γ ≤ y ∈ᴮ d.labelCarrier)
    (hF : Γ ≤ bSet.pair a f ∈ᴮ T) :
    Γ ⊓ (bSet.pair q y ∈ᴮ namedTranscriptTableLift d T) = Γ ⊓ (bSet.pair z y ∈ᴮ f) := by
  rw [namedTranscriptTableLift_pair,← inf_assoc,inf_eq_left.mpr (le_inf hq hy)]
  apply le_antisymm
  · apply le_inf inf_le_left
    unfold transcriptTableValue
    simp only [inf_iSup_eq']
    apply iSup_le
    intro u
    apply iSup_le
    intro b
    apply iSup_le
    intro g
    let D := Γ ⊓ (((q =ᴮ bSet.pair u b) ⊓ (bSet.pair b g ∈ᴮ T)) ⊓ (bSet.pair u y ∈ᴮ g))
    have hD : D ≤ Γ := inf_le_left
    have hk : D ≤ bSet.pair z a =ᴮ bSet.pair u b := bSet.bv_trans (bSet.bv_symm (hD.trans hKey))
      (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have he := bSet.pair_eq_pair_iff.mp hk
    have hf : D ≤ f =ᴮ g := bSet.eq_of_is_func_of_eq (hD.trans hT) he.2 (hD.trans hF)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm he.1) bSet.bv_refl) (bSet.bv_symm hf)
      (inf_le_right.trans inf_le_right)
  · apply le_inf inf_le_left
    exact le_iSup_of_le z (le_iSup_of_le a (le_iSup_of_le f
      (le_inf (le_inf (inf_le_left.trans hKey) (inf_le_left.trans hF)) inf_le_right)))

theorem namedTranscriptTable_lookup {Γ : B} (d : ModelRiskCutNames B) {T a : bSet B}
    (hT : Γ ≤ bSet.is_func' d.obsCarrier (bSet.functions (transcriptJoint d) d.labelCarrier) T)
    (ha : Γ ≤ a ∈ᴮ d.obsCarrier) :
    ∃ f : bSet B, (Γ ≤ bSet.is_function (transcriptJoint d) d.labelCarrier f) ∧ (Γ ≤ bSet.pair a f ∈ᴮ T) := by
  obtain ⟨f,hf⟩ := bSet.exists_convert
    ((le_inf ((hT.trans inf_le_right).trans (iInf_le _ a)) ha).trans bv_imp_elim)
    (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨f,bSet.mem_functions_iff.mp (hf.trans inf_le_left),hf.trans inf_le_right⟩

theorem namedTranscriptTableLift_is_function {Γ : B} (d : ModelRiskCutNames B) (T : bSet B)
    (hT : Γ ≤ bSet.is_function d.obsCarrier (bSet.functions (transcriptJoint d) d.labelCarrier) T) :
    Γ ≤ bSet.is_function (modelDecisionDomain d) d.labelCarrier (namedTranscriptTableLift d T) := by
  let G := namedTranscriptTableLift d T
  let U := modelDecisionDomain d
  have hSub : Γ ≤ G ⊆ᴮ bSet.prod U d.labelCarrier := bSet.subset.mk_subset
  apply le_inf _ hSub
  apply le_inf
  · apply le_iInf
    intro q
    apply le_iInf
    intro r
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let D := (Γ ⊓ ((bSet.pair q y ∈ᴮ G) ⊓ (bSet.pair r z ∈ᴮ G))) ⊓ (q =ᴮ r)
    have hD : D ≤ Γ := inf_le_left.trans inf_le_left
    have hTy : D ≤ bSet.pair q y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hTz : D ≤ bSet.pair q z ∈ᴮ G :=
      bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
        (inf_le_left.trans (inf_le_right.trans inf_le_right))
    have hY := bSet.mem_of_mem_subset (hD.trans hSub) hTy
    have hZ := bSet.mem_of_mem_subset (hD.trans hSub) hTz
    have hq := bSet.mem_left_of_prod_mem hY
    obtain ⟨w,_,a,ha,hKey⟩ := bSet.mem_prod_iff₂.mp hq
    obtain ⟨f,hFun,hf⟩ := namedTranscriptTable_lookup d (hD.trans (hT.trans inf_le_left)) ha
    have hEval (v : bSet B) (hv : D ≤ v ∈ᴮ d.labelCarrier) (h : D ≤ bSet.pair q v ∈ᴮ G) :
        D ≤ bSet.pair w v ∈ᴮ f :=
      ((le_inf le_rfl h).trans_eq (namedTranscriptTableLift_lookup d
        (hD.trans (hT.trans (inf_le_left.trans inf_le_left))) hKey hq hv hf)).trans inf_le_right
    exact bSet.eq_of_is_func_of_eq (hFun.trans (inf_le_left.trans inf_le_left)) bSet.bv_refl
      (hEval y (bSet.mem_right_of_prod_mem hY) hTy) (hEval z (bSet.mem_right_of_prod_mem hZ) hTz)
  · apply le_iInf
    intro q
    rw [← deduction]
    let D := Γ ⊓ (q ∈ᴮ U)
    have hD : D ≤ Γ := inf_le_left
    have hq : D ≤ q ∈ᴮ U := inf_le_right
    obtain ⟨z,hz,a,ha,hKey⟩ := bSet.mem_prod_iff₂.mp hq
    obtain ⟨f,hFun,hf⟩ := namedTranscriptTable_lookup d (hD.trans (hT.trans inf_le_left)) ha
    have hOut := (le_inf ((hFun.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ z)) hz).trans bv_imp_elim
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    have hy : D ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair z y ∈ᴮ f)) ≤ y ∈ᴮ d.labelCarrier :=
      inf_le_right.trans inf_le_left
    refine le_inf hy ?_
    exact ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans_eq
      (namedTranscriptTableLift_lookup d (inf_le_left.trans (hD.trans (hT.trans (inf_le_left.trans inf_le_left))))
        (inf_le_left.trans hKey) (inf_le_left.trans hq) hy (inf_le_left.trans hf)).symm).trans inf_le_right

#print axioms namedTranscriptTableLift_is_function

end A4CH
