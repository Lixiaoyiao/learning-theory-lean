import A4CHBayesPrefixGoodHigh

/-! Actual joint high-score and label graphs at a fixed observed
transcript. The joint record is not restricted to an atomic fibre. -/

open Lattice A4Borel A4SectionRisk
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev transcriptJoint (d : ModelRiskCutNames B) := bSet.prod d.training d.testing

abbrev transcriptFibreObs (d : ModelRiskCutNames B) (t x a : bSet B) : B :=
  bSet.pair (bSet.pair t x) a ∈ᴮ d.obsGraph

abbrev transcriptFibreLabel (d : ModelRiskCutNames B) (t x y : bSet B) : B :=
  bSet.pair (bSet.pair t x) y ∈ᴮ d.labelGraph

private theorem transcriptObs_point_ext (d : ModelRiskCutNames B) (t a : bSet B) :
    bSet.B_ext (fun x => transcriptFibreObs d t x a) :=
  bSet.B_ext_term (fun k => bSet.pair k a ∈ᴮ d.obsGraph) (bSet.pair t)
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)

def namedTranscriptObservedRow (d : ModelRiskCutNames B) (t a H : bSet B) : bSet B :=
  bSet.subset.mk (u := (transcriptJoint d)) (fun k =>
    ((transcriptJoint d).func k ∈ᴮ H) ⊓ transcriptFibreObs d t ((transcriptJoint d).func k) a)

theorem namedTranscriptObservedRow_mem (d : ModelRiskCutNames B) (t a H x : bSet B) :
    (x ∈ᴮ namedTranscriptObservedRow d t a H) =
      (x ∈ᴮ (transcriptJoint d)) ⊓ ((x ∈ᴮ H) ⊓ transcriptFibreObs d t x a) :=
  comprehension_mem_value (transcriptJoint d) (fun x => (x ∈ᴮ H) ⊓ transcriptFibreObs d t x a)
    (bSet.B_ext_inf bSet.B_ext_mem_left (transcriptObs_point_ext d t a)) x

def namedTranscriptHighGraph (d : ModelRiskCutNames B) (t H : OmegaScoreIndex B → bSet B)
    (a : bSet B) : bSet B :=
  namedOmegaScoreTable (fun i => namedTranscriptObservedRow d (t i) a (H i))

theorem namedTranscriptHighGraph_lookup (d : ModelRiskCutNames B) (t H : OmegaScoreIndex B → bSet B)
    (a x : bSet B) (i : OmegaScoreIndex B) :
    (bSet.pair ((omegaOne : bSet B).func i) x ∈ᴮ namedTranscriptHighGraph d t H a) =
      (x ∈ᴮ (transcriptJoint d)) ⊓ ((x ∈ᴮ H i) ⊓ transcriptFibreObs d (t i) x a) := by
  rw [namedTranscriptHighGraph,namedOmegaScoreTable_lookup,namedTranscriptObservedRow_mem]

private def transcriptFibreLabelValue (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B) (k y : bSet B) : B :=
  ⨆ i : OmegaScoreIndex B, ⨆ x : bSet B,
    (k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x) ⊓ transcriptFibreLabel d (t i) x y

def namedTranscriptLabelGraph (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B) : bSet B :=
  namedPairRelation (bSet.prod omegaOne (transcriptJoint d)) d.labelCarrier (transcriptFibreLabelValue d t)

private theorem transcriptFibreLabelValue_lookup (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (x y : bSet B) (i : OmegaScoreIndex B) :
    transcriptFibreLabelValue d t (bSet.pair ((omegaOne : bSet B).func i) x) y = transcriptFibreLabel d (t i) x y := by
  unfold transcriptFibreLabelValue
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro u
    let Δ := ((bSet.pair ((omegaOne : bSet B).func i) x) =ᴮ bSet.pair ((omegaOne : bSet B).func j) u) ⊓
      transcriptFibreLabel d (t j) u y
    have he := bSet.pair_eq_pair_iff.mp (show Δ ≤ _ from inf_le_left)
    by_cases h : i = j
    · subst j
      exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm he.2)) bSet.bv_refl) bSet.bv_refl inf_le_right
    · exact (he.1.trans_eq (omegaOne_checkedIndex_sep i j h)).trans bot_le
  · exact le_iSup_of_le i (le_iSup_of_le x (le_inf bSet.bv_refl le_rfl))

theorem namedTranscriptLabelGraph_lookup (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (x y : bSet B) (i : OmegaScoreIndex B) :
    (bSet.pair (bSet.pair ((omegaOne : bSet B).func i) x) y ∈ᴮ namedTranscriptLabelGraph d t) =
      ((x ∈ᴮ (transcriptJoint d)) ⊓ (y ∈ᴮ d.labelCarrier)) ⊓ transcriptFibreLabel d (t i) x y := by
  unfold namedTranscriptLabelGraph
  have h1 (y : bSet B) : bSet.B_ext (fun k => transcriptFibreLabelValue d t k y) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const))
  have h2 (k : bSet B) : bSet.B_ext (transcriptFibreLabelValue d t k) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))
  rw [namedPairRelation_mem _ _ (transcriptFibreLabelValue d t) h1 h2,transcriptFibreLabelValue_lookup]
  have ht : (⊤ : B) ≤ ((omegaOne : bSet B).func i) ∈ᴮ omegaOne := by
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have he : (bSet.pair ((omegaOne : bSet B).func i) x ∈ᴮ bSet.prod omegaOne (transcriptJoint d)) = (x ∈ᴮ (transcriptJoint d)) :=
    le_antisymm (bSet.mem_right_of_prod_mem le_rfl) (bSet.prod_mem (le_top.trans ht) le_rfl)
  rw [he]

private theorem namedTranscriptLabelGraph_read {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (x y k : bSet B) (i : OmegaScoreIndex B)
    (hk : Γ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x)
    (hx : Γ ≤ x ∈ᴮ (transcriptJoint d)) (hy : Γ ≤ y ∈ᴮ d.labelCarrier) :
    Γ ⊓ (bSet.pair k y ∈ᴮ namedTranscriptLabelGraph d t) =
      Γ ⊓ transcriptFibreLabel d (t i) x y := by
  let G := namedTranscriptLabelGraph d t
  let k' := bSet.pair ((omegaOne : bSet B).func i) x
  have he : Γ ⊓ (bSet.pair k y ∈ᴮ G) = Γ ⊓ (bSet.pair k' y ∈ᴮ G) := by
    apply le_antisymm
    · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans hk) bSet.bv_refl)
        bSet.bv_refl inf_le_right)
    · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans hk)) bSet.bv_refl)
        bSet.bv_refl inf_le_right)
  rw [he,show (bSet.pair k' y ∈ᴮ G) = _ from namedTranscriptLabelGraph_lookup d t x y i,
    ← inf_assoc,inf_eq_left.mpr (le_inf hx hy)]

theorem namedTranscriptLabelGraph_typed {Γ : B} (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
     (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph) :
    Γ ≤ bSet.is_func' (bSet.prod omegaOne (transcriptJoint d)) d.labelCarrier (namedTranscriptLabelGraph d t) := by
  let G := namedTranscriptLabelGraph d t
  let K := bSet.prod omegaOne (transcriptJoint d)
  have hSub : Γ ≤ G ⊆ᴮ bSet.prod K d.labelCarrier := bSet.subset.mk_subset
  apply le_inf
  · apply le_iInf
    intro k
    apply le_iInf
    intro l
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let D := (Γ ⊓ ((bSet.pair k y ∈ᴮ G) ⊓ (bSet.pair l z ∈ᴮ G))) ⊓ (k =ᴮ l)
    have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
    have hY : D ≤ bSet.pair k y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hZ : D ≤ bSet.pair k z ∈ᴮ G := bSet.mem_congr
      (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
    have hKY := bSet.mem_of_mem_subset (hΓ.trans hSub) hY
    have hKZ := bSet.mem_of_mem_subset (hΓ.trans hSub) hZ
    obtain ⟨j,hj,x,hx,hk⟩ := bSet.mem_prod_iff₂.mp (bSet.mem_left_of_prod_mem hKY)
    have hDJ : D ≤ ⨆ i : OmegaScoreIndex B, j =ᴮ (omegaOne : bSet B).func i :=
      hj.trans_eq (omegaOne_checkedIndex_cover j)
    refine (le_inf le_rfl hDJ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Θ := D ⊓ (j =ᴮ (omegaOne : bSet B).func i)
    have hK : Θ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x :=
      bSet.bv_trans (inf_le_left.trans hk) (bSet.pair_congr inf_le_right bSet.bv_refl)
    have hRead (a : bSet B) (ha : D ≤ a ∈ᴮ d.labelCarrier) (hA : D ≤ bSet.pair k a ∈ᴮ G) :
        Θ ≤ transcriptFibreLabel d (t i) x a :=
      ((le_inf le_rfl (inf_le_left.trans hA)).trans_eq
        (namedTranscriptLabelGraph_read d t x a k i hK (inf_le_left.trans hx) (inf_le_left.trans ha))).trans inf_le_right
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans (hΓ.trans (hLab.trans inf_le_left))) bSet.bv_refl
      (hRead y (bSet.mem_right_of_prod_mem hKY) hY) (hRead z (bSet.mem_right_of_prod_mem hKZ) hZ)
  · apply le_iInf
    intro k
    rw [← deduction]
    let D := Γ ⊓ (k ∈ᴮ K)
    obtain ⟨j,hj,x,hx,hk⟩ := bSet.mem_prod_iff₂.mp (show D ≤ k ∈ᴮ K from inf_le_right)
    have hDJ : D ≤ ⨆ i : OmegaScoreIndex B, j =ᴮ (omegaOne : bSet B).func i :=
      hj.trans_eq (omegaOne_checkedIndex_cover j)
    refine (le_inf le_rfl hDJ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Θ := D ⊓ (j =ᴮ (omegaOne : bSet B).func i)
    have hΓ : Θ ≤ Γ := inf_le_left.trans inf_le_left
    have hK : Θ ≤ k =ᴮ bSet.pair ((omegaOne : bSet B).func i) x :=
      bSet.bv_trans (inf_le_left.trans hk) (bSet.pair_congr inf_le_right bSet.bv_refl)
    have hKey := bSet.prod_mem (hΓ.trans (hTarget i)) (inf_le_left.trans hx)
    have hOut := (le_inf (hΓ.trans ((hLab.trans inf_le_right).trans (iInf_le _ (bSet.pair (t i) x))))
      hKey).trans bv_imp_elim
    refine (le_inf le_rfl hOut).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    have hy : Θ ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ transcriptFibreLabel d (t i) x y) ≤ y ∈ᴮ d.labelCarrier :=
      inf_le_right.trans inf_le_left
    refine le_inf hy ?_
    exact ((le_inf le_rfl (inf_le_right.trans inf_le_right)).trans_eq
      (namedTranscriptLabelGraph_read d t x y k i (inf_le_left.trans hK)
        (inf_le_left.trans (inf_le_left.trans hx)) hy).symm).trans inf_le_right

#print axioms namedTranscriptHighGraph_lookup
#print axioms namedTranscriptLabelGraph_lookup

end A4CH
