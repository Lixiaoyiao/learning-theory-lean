import A4CHNamedOmegaScoreTable
import A4CHPrefixMajorityGraph

/-! Materialize eligibility and labels on the actual decision keys
(target ordinal,(training/test record, observed transcript)). -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem omegaIndex_mem (i : (omegaOne : bSet B).type) :
    (⊤ : B) ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne := by
  rw [bSet.mem_unfold]
  exact le_iSup_of_le i (le_inf (le_top.trans_eq (bSet.check_bval_top PSet.aleph_one (i := i)).symm) bSet.bv_refl)

private theorem productPair_mem_eq (U V z a : bSet B) :
    (bSet.pair z a ∈ᴮ bSet.prod U V) = (z ∈ᴮ U) ⊓ (a ∈ᴮ V) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

private theorem pairMem_eq_on {D : B} {g u v z : bSet B} (h : D ≤ u =ᴮ v) :
    D ⊓ (bSet.pair u z ∈ᴮ g) = D ⊓ (bSet.pair v z ∈ᴮ g) := by
  apply le_antisymm
  · exact le_inf inf_le_left
      (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl inf_le_right)
  · exact le_inf inf_le_left
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl)
        bSet.bv_refl inf_le_right)

private theorem obsRow_ext (obs t a : bSet B) :
    bSet.B_ext (fun z => bSet.pair (bSet.pair t z) a ∈ᴮ obs) :=
  bSet.B_ext_term (fun k => bSet.pair k a ∈ᴮ obs) (bSet.pair t)
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)

/-- A key for ordinal i is eligible precisely when its observed
transcript is the output of that target's observation graph. -/
def namedOmegaEligibility (Z A obs : bSet B) (target : (omegaOne : bSet B).type → bSet B) : bSet B :=
  namedOmegaScoreTable (fun i => namedPairRelation Z A
    (fun z a => bSet.pair (bSet.pair (target i) z) a ∈ᴮ obs))

theorem namedOmegaEligibility_lookup (Z A obs : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type) (z a : bSet B) :
    (bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a) ∈ᴮ namedOmegaEligibility Z A obs target) =
      ((z ∈ᴮ Z) ⊓ (a ∈ᴮ A)) ⊓ (bSet.pair (bSet.pair (target i) z) a ∈ᴮ obs) := by
  rw [namedOmegaEligibility,namedOmegaScoreTable_lookup]
  exact namedPairRelation_mem Z A _ (obsRow_ext obs (target i)) (fun _ => bSet.B_ext_pair_mem_right) z a

theorem namedOmegaEligibility_lookup_on {D : B} {Z A obs j z a : bSet B}
    (target : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (hj : D ≤ j =ᴮ (omegaOne : bSet B).func i) (hz : D ≤ z ∈ᴮ Z) (ha : D ≤ a ∈ᴮ A) :
    D ⊓ (bSet.pair j (bSet.pair z a) ∈ᴮ namedOmegaEligibility Z A obs target) =
      D ⊓ (bSet.pair (bSet.pair (target i) z) a ∈ᴮ obs) := by
  rw [pairMem_eq_on hj,namedOmegaEligibility_lookup,← inf_assoc,inf_eq_left.mpr (le_inf hz ha)]

private def ordinalLabelValue (lab : bSet B) (target : (omegaOne : bSet B).type → bSet B)
    (u y : bSet B) : B :=
  ⨆ i : (omegaOne : bSet B).type, ⨆ z : bSet B, ⨆ a : bSet B,
    (u =ᴮ bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a)) ⊓
      (bSet.pair (bSet.pair (target i) z) y ∈ᴮ lab)

private theorem ordinalLabelValue_key_ext (lab : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (y : bSet B) :
    bSet.B_ext (fun u => ordinalLabelValue lab target u y) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)))

private theorem ordinalLabelValue_label_ext (lab : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (u : bSet B) :
    bSet.B_ext (ordinalLabelValue lab target u) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))

/-- The named label graph is keyed by the ordinal and full decision
record, even when the observation values differ between targets. -/
def namedOmegaLabels (Z A Y lab : bSet B) (target : (omegaOne : bSet B).type → bSet B) : bSet B :=
  namedPairRelation (bSet.prod omegaOne (bSet.prod Z A)) Y (ordinalLabelValue lab target)

private theorem ordinalLabelValue_lookup (lab : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type) (z a y : bSet B) :
    ordinalLabelValue lab target (bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a)) y =
      (bSet.pair (bSet.pair (target i) z) y ∈ᴮ lab) := by
  unfold ordinalLabelValue
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro w
    apply iSup_le
    intro b
    have he := bSet.pair_eq_pair_iff.mp (show
        ((bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a) =ᴮ
          bSet.pair ((omegaOne : bSet B).func j) (bSet.pair w b)) ⊓
            (bSet.pair (bSet.pair (target j) w) y ∈ᴮ lab)) ≤ _ from inf_le_left)
    by_cases hij : i = j
    · subst j
      have hz := (bSet.pair_eq_pair_iff.mp he.2).1
      exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hz)) bSet.bv_refl)
        bSet.bv_refl inf_le_right
    · exact (he.1.trans_eq (omegaOne_checkedIndex_sep i j hij)).trans bot_le
  · exact le_iSup_of_le i (le_iSup_of_le z (le_iSup_of_le a (le_inf bSet.bv_refl le_rfl)))

theorem namedOmegaLabels_lookup (Z A Y lab : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type) (z a y : bSet B) :
    (bSet.pair (bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a)) y ∈ᴮ namedOmegaLabels Z A Y lab target) =
      (((z ∈ᴮ Z) ⊓ (a ∈ᴮ A)) ⊓ (y ∈ᴮ Y)) ⊓ (bSet.pair (bSet.pair (target i) z) y ∈ᴮ lab) := by
  unfold namedOmegaLabels
  rw [namedPairRelation_mem _ _ _ (ordinalLabelValue_key_ext lab target) (ordinalLabelValue_label_ext lab target),
    ordinalLabelValue_lookup,productPair_mem_eq,productPair_mem_eq]
  rw [show ((omegaOne : bSet B).func i ∈ᴮ omegaOne) = ⊤ from le_antisymm le_top (omegaIndex_mem i),top_inf_eq]

theorem namedOmegaLabels_lookup_on {D : B} {Z A Y lab j z a y : bSet B}
    (target : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (hj : D ≤ j =ᴮ (omegaOne : bSet B).func i) (hz : D ≤ z ∈ᴮ Z) (ha : D ≤ a ∈ᴮ A) (hy : D ≤ y ∈ᴮ Y) :
    D ⊓ (bSet.pair (bSet.pair j (bSet.pair z a)) y ∈ᴮ namedOmegaLabels Z A Y lab target) =
      D ⊓ (bSet.pair (bSet.pair (target i) z) y ∈ᴮ lab) := by
  rw [pairMem_eq_on (bSet.pair_congr hj bSet.bv_refl),namedOmegaLabels_lookup,← inf_assoc,
    inf_eq_left.mpr (le_inf (le_inf hz ha) hy)]

/-- A functional original label graph gives a functional label graph on
the actual ordinal/transcript decision keys. -/
theorem namedOmegaLabels_is_func {D : B} (Z A Y lab : bSet B)
    (target : (omegaOne : bSet B).type → bSet B) (hF : D ≤ bSet.is_func lab) :
    D ≤ bSet.is_func (namedOmegaLabels Z A Y lab target) := by
  let L := namedOmegaLabels Z A Y lab target
  apply le_iInf
  intro u
  apply le_iInf
  intro v
  apply le_iInf
  intro y
  apply le_iInf
  intro w
  rw [← deduction,← deduction]
  let C : B := (D ⊓ ((bSet.pair u y ∈ᴮ L) ⊓ (bSet.pair v w ∈ᴮ L))) ⊓ (u =ᴮ v)
  change C ≤ y =ᴮ w
  have hCD : C ≤ D := inf_le_left.trans inf_le_left
  have hy : C ≤ bSet.pair u y ∈ᴮ L := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have hw : C ≤ bSet.pair u w ∈ᴮ L :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
  have hSub : C ≤ L ⊆ᴮ bSet.prod (bSet.prod omegaOne (bSet.prod Z A)) Y := bSet.subset.mk_subset
  obtain ⟨j,hj,q,hq,hu⟩ := bSet.mem_prod_iff₂.mp
    (bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset hSub hy))
  obtain ⟨z,hz,a,ha,hqa⟩ := bSet.mem_prod_iff₂.mp hq
  have hu' : C ≤ u =ᴮ bSet.pair j (bSet.pair z a) :=
    bSet.bv_trans hu (bSet.pair_congr bSet.bv_refl hqa)
  have hy' : C ≤ bSet.pair (bSet.pair j (bSet.pair z a)) y ∈ᴮ L :=
    bSet.mem_congr (bSet.pair_congr hu' bSet.bv_refl) bSet.bv_refl hy
  have hw' : C ≤ bSet.pair (bSet.pair j (bSet.pair z a)) w ∈ᴮ L :=
    bSet.mem_congr (bSet.pair_congr hu' bSet.bv_refl) bSet.bv_refl hw
  rw [omegaOne_checkedIndex_cover] at hj
  refine (le_inf le_rfl hj).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let R := C ⊓ (j =ᴮ (omegaOne : bSet B).func i)
  have hRy : R ≤ y ∈ᴮ Y := inf_le_left.trans (bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset hSub hy))
  have hRw : R ≤ w ∈ᴮ Y := inf_le_left.trans (bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset hSub hw))
  have hRead (b : bSet B) (hB : R ≤ b ∈ᴮ Y) (ht : C ≤ bSet.pair (bSet.pair j (bSet.pair z a)) b ∈ᴮ L) :
      R ≤ bSet.pair (bSet.pair (target i) z) b ∈ᴮ lab :=
    ((le_inf le_rfl (inf_le_left.trans ht)).trans_eq
      (namedOmegaLabels_lookup_on target i inf_le_right (inf_le_left.trans hz) (inf_le_left.trans ha) hB)).trans inf_le_right
  exact bSet.eq_of_is_func_of_eq (inf_le_left.trans (hCD.trans hF)) bSet.bv_refl
    (hRead y hRy hy') (hRead w hRw hw')

#print axioms namedOmegaEligibility_lookup_on
#print axioms namedOmegaLabels_lookup_on
#print axioms namedOmegaLabels_is_func
end A4CH

