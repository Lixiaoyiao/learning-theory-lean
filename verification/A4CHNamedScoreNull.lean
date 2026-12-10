import A4CHNamedHahnPartitions
import A4CHNamedHahnScale

/-! Strict gaps between scalar multiples imply nullity for the actual
bounded probability cut. Countable null covers remain null. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- A nonnegative bounded named mass cannot support two ordered
incompatible scalar thresholds, unless it has zero mass on the condition. -/
theorem namedMass_zero_of_scale_gap {G : B} {M : bSet B} {a b : ℚ}
    (ha : 0 < a) (hab : a < b) (hM : G ≤ M ∈ᴮ roundedCutCarrier B)
    (hM0 : G ≤ checkedCut 0 ⊆ᴮ M) (hM1 : G ≤ M ⊆ᴮ checkedCut 1)
    (hGap : G ≤ scaleCut b M ⊆ᴮ scaleCut a M) :
    G ≤ M ⊆ᴮ checkedCut 0 := by
  apply cutSubset_of_checked (roundedCut_subset hM)
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < 0
  · rw [if_pos hq]
    exact le_top
  rw [if_neg hq]
  have hRound : G ≤ (rationalTag q ∈ᴮ M) ⟹
      (⨆ s : {s : ℚ // q < s}, rationalTag s.val ∈ᴮ M) :=
    (hM.trans_eq (roundedCutCarrier_mem M)).trans (inf_le_right.trans (iInf_le _ q))
  rw [← deduction] at hRound
  refine (le_inf inf_le_left hRound).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro s
  let D := G ⊓ (rationalTag s.val ∈ᴮ M)
  change D ≤ ⊥
  have hs : 0 < s.val := (le_of_not_gt hq).trans_lt s.property
  let d := (b-a)*s.val/(2*a)
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr hab) hs) (by positivity)
  have hb : 0 < b := ha.trans hab
  have hlo : D ≤ rationalTag (-1) ∈ᴮ M :=
    bSet.mem_of_mem_subset (inf_le_left.trans hM0) (by rw [checkedCut_mem,if_pos (by norm_num)]; exact le_top)
  have hhi (r : ℚ) (hr : 1 < r) : D ≤ (rationalTag r ∈ᴮ M)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have hAt := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hM1))
      (inf_le_right : D ⊓ (rationalTag r ∈ᴮ M) ≤ rationalTag r ∈ᴮ M)
    simpa only [checkedCut_mem,if_neg (not_lt_of_ge hr.le)] using hAt
  have hCover := assignedRational_brackets (fun r => rationalTag r ∈ᴮ M) (-1) 1 d hd hlo hhi
  refine (le_inf le_rfl hCover).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro r
  let E := D ⊓ ((rationalTag r ∈ᴮ M) ⊓ (rationalTag (r+d) ∈ᴮ M)ᶜ)
  change E ≤ ⊥
  let t := max r s.val
  have hE : E ≤ rationalTag t ∈ᴮ M := by
    by_cases h : r ≤ s.val
    · rw [show t = s.val from max_eq_right h]
      exact inf_le_left.trans inf_le_right
    · rw [show t = r from max_eq_left (le_of_not_ge h)]
      exact inf_le_right.trans inf_le_left
  have hEb : E ≤ rationalTag (b*t) ∈ᴮ scaleCut b M := by
    rw [scaleCut_mem hb,mul_comm b t,mul_div_cancel_right₀ _ hb.ne']
    exact hE
  have hEa : E ≤ rationalTag (b*t/a) ∈ᴮ M := by
    rw [← scaleCut_mem ha]
    exact bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hGap)) hEb
  have he : d*a = (b-a)*s.val/2 := by
    dsimp [d]
    field_simp [ha.ne']
  have hlt : r+d < b*t/a := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left r s.val) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right r s.val) (sub_nonneg.mpr hab.le)
    have h₃ : 0 < (b-a)*s.val := mul_pos (sub_pos.mpr hab) hs
    apply (lt_div_iff₀ ha).mpr
    rw [add_mul,he]
    linarith
  have hAt := (le_inf (inf_le_left.trans inf_le_left : E ≤ G) hEa).trans (cut_down hM hlt)
  exact (le_inf hAt (inf_le_right.trans inf_le_right)).trans inf_compl_eq_bot.le

private theorem zeroCharge_countable (G : B) (σ : bSet B) :
    NamedCountablyAdditiveCutCharge G σ (fun _ => checkedCut 0) := by
  have hZero : (⊤ : B) ≤ addCut (checkedCut 0) (checkedCut 0) =ᴮ checkedCut 0 := by
    simpa only [add_zero] using (addCut_checked 0 0 : (⊤ : B) ≤ _)
  refine ⟨⟨fun _ => le_top.trans (checkedCut_typed 0),fun _ => bSet.subset_self,
    ?_,fun _ _ => bSet.bv_refl,fun _ _ => le_top.trans hZero⟩,bSet.bv_refl,
    fun _ _ => bSet.subset_self,?_⟩
  · intro U
    exact le_top.trans (namedCheckedCut_mono 0 1 (by norm_num))
  · intro D E hDG hE hDisj
    apply namedCut_eq_of_checked_mem (C := checkedCut 0) (D := countableCutSup fun _ => checkedCut 0)
      (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
    intro q
    rw [countableCutSup_mem,iSup_const]

/-- If a measurable event is covered by countably many regions and each
measurable portion of a region inside the event is null, then the event is
null. The theorem constructs the disjoint pieces before taking their sum. -/
theorem namedMass_null_of_countable_cover {G D : B} {X σ U : bSet B} (law : bSet B → bSet B)
    (hDG : D ≤ G) (hS : G ≤ sigmaFamilyValue X σ)
    (hL : NamedCountablyAdditiveCutCharge G σ law)
    (F : ℕ → bSet B) (hU : D ≤ U ∈ᴮ σ) (hF : ∀ n, D ≤ F n ∈ᴮ σ)
    (hCover : D ≤ U ⊆ᴮ namedIndexedUnion F)
    (hNull : ∀ n (V : bSet B), D ≤ V ∈ᴮ σ → D ≤ V ⊆ᴮ U → D ≤ V ⊆ᴮ F n →
      D ≤ law V ⊆ᴮ checkedCut 0) :
    D ≤ law U ⊆ᴮ checkedCut 0 := by
  obtain ⟨E,hE,hEF,hEU,hDis,hEq⟩ :=
    exists_named_disjoint_refinement_of_cover F (hDG.trans hS) hU hF hCover
  apply (namedCutSlackLE_zero_iff ((le_inf hDG hU).trans (hL.typed U))).mp
  apply namedCutSlackLE_eq ((le_inf hDG hEq).trans (hL.ext _ _)) bSet.bv_refl
  apply namedCutSlackLE_countable_events law (fun _ => checkedCut 0) E (fun _ => 0) 0
    hDG hS hL (zeroCharge_countable G σ) hE hDis
  · intro n
    exact (namedCutSlackLE_zero_iff ((le_inf hDG (hE n)).trans (hL.typed (E n)))).mpr
      (hNull n (E n) (hE n) (hEU n) (hEF n))
  · intro n
    simp

#print axioms namedMass_zero_of_scale_gap
#print axioms namedMass_null_of_countable_cover
end A4CH

