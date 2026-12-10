import A4CHAtomicSelectedPredictor

/-! Measurability on a fixed atomic training/observation fiber.
The selected finite or countable test labels are combined by the
ordinary completed test sigma algebra. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedRelativeMeet (X P Q : bSet B) : bSet B :=
  namedRelativeComplement X (namedUnion₂ (namedRelativeComplement X P) (namedRelativeComplement X Q))

theorem namedRelativeMeet_mem (X P Q z : bSet B) :
    (z ∈ᴮ namedRelativeMeet X P Q) = (z ∈ᴮ X) ⊓ ((z ∈ᴮ P) ⊓ (z ∈ᴮ Q)) := by
  unfold namedRelativeMeet
  rw [namedRelativeComplement_mem,namedUnion₂_mem,namedRelativeComplement_mem,namedRelativeComplement_mem]
  simp only [compl_sup,compl_inf,compl_compl]
  let A := z ∈ᴮ X
  let p := z ∈ᴮ P
  let q := z ∈ᴮ Q
  have h (u : B) : A ⊓ (Aᶜ ⊔ u) = A ⊓ u := by
    rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  change A ⊓ ((Aᶜ ⊔ p) ⊓ (Aᶜ ⊔ q)) = _
  calc
    _ = (A ⊓ (Aᶜ ⊔ p)) ⊓ (Aᶜ ⊔ q) := by ac_rfl
    _ = (A ⊓ p) ⊓ (Aᶜ ⊔ q) := by rw [h]
    _ = p ⊓ (A ⊓ (Aᶜ ⊔ q)) := by ac_rfl
    _ = p ⊓ (A ⊓ q) := by rw [h]
    _ = A ⊓ (p ⊓ q) := by ac_rfl

theorem namedRelativeMeet_sigma {Γ : B} {X S P Q : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hP : Γ ≤ P ∈ᴮ S) (hQ : Γ ≤ Q ∈ᴮ S) :
    Γ ≤ namedRelativeMeet X P Q ∈ᴮ S :=
  namedRelativeComplement_sigma hS (namedUnion₂_sigma hS (namedRelativeComplement_sigma hS hP)
    (namedRelativeComplement_sigma hS hQ))

private abbrev labelAt (L i x y : bSet B) : B := bSet.pair (bSet.pair i x) y ∈ᴮ L

private theorem labelAt_point_ext (L i y : bSet B) : bSet.B_ext (fun x => labelAt L i x y) :=
  bSet.B_ext_term (fun u => bSet.pair u y ∈ᴮ L) (fun x => bSet.pair i x)
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)

def namedAtomicAgreement (X Y L i j : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => ⨆ y : bSet B,
    (y ∈ᴮ Y) ⊓ (labelAt L i (X.func k) y ⊓ labelAt L j (X.func k) y))

theorem namedAtomicAgreement_mem (X Y L i j x : bSet B) :
    (x ∈ᴮ namedAtomicAgreement X Y L i j) = (x ∈ᴮ X) ⊓
      ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (labelAt L i x y ⊓ labelAt L j x y) :=
  comprehension_mem_value X _ (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf (labelAt_point_ext L i y) (labelAt_point_ext L j y)))) x

def namedAtomicDefaultAgreement (X L i default : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => labelAt L i (X.func k) default)

theorem namedAtomicDefaultAgreement_mem (X L i default x : bSet B) :
    (x ∈ᴮ namedAtomicDefaultAgreement X L i default) = (x ∈ᴮ X) ⊓ labelAt L i x default :=
  comprehension_mem_value X _ (labelAt_point_ext L i default) x

def namedAtomicFiberSuccess (X U J Y R L default i : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => ⨆ y : bSet B, (y ∈ᴮ Y) ⊓
    (labelAt L i (X.func k) y ⊓ (bSet.pair (X.func k) y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)))

theorem namedAtomicFiberSuccess_mem (X U J Y R L default i x : bSet B) :
    (x ∈ᴮ namedAtomicFiberSuccess X U J Y R L default i) =
      (x ∈ᴮ X) ⊓ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓
        (labelAt L i x y ⊓ (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default)) :=
  comprehension_mem_value X _ (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf (labelAt_point_ext L i y) bSet.B_ext_pair_mem_left))) x

private def namedAtomicRestrictTests (X U J R : bSet B) : bSet B :=
  namedPairRelation U X (fun j x => (j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R))

private theorem namedAtomicRestrictTests_pair (X U J R j x : bSet B) :
    (bSet.pair j x ∈ᴮ namedAtomicRestrictTests X U J R) =
      ((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ ((j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R)) :=
  namedPairRelation_mem U X _ (fun _ => bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
    (fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right) j x

private theorem namedSelectedAtomicTest_eq_earliest (X U J R : bSet B) :
    namedSelectedAtomicTest X U J R = namedEarliestTestGraph X U (namedAtomicRestrictTests X U J R) := rfl

private theorem namedAtomicRestrictedSections_sigma {Γ : B} {X S U J R : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S)
    (hR : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ U) ⟹ (namedRelationSection X R j ∈ᴮ S)) :
    Γ ≤ ⨅ j : bSet B, (j ∈ᴮ U) ⟹
      (namedRelationSection X (namedAtomicRestrictTests X U J R) j ∈ᴮ S) := by
  apply le_iInf
  intro j
  rw [← deduction]
  let Δ := Γ ⊓ (j ∈ᴮ U)
  let A := namedRelationSection X (namedAtomicRestrictTests X U J R) j
  let C := namedRelationSection X R j
  let e := j ∈ᴮ J
  have he : Δ = (Δ ⊓ e) ⊔ (Δ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change Δ ≤ A ∈ᴮ S
  rw [he]
  apply sup_le
  · have hSub : Δ ⊓ e ≤ A =ᴮ C := by
      apply bSet.subset_ext
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelationSection_mem,namedRelationSection_mem,namedAtomicRestrictTests_pair]
        exact le_inf (inf_le_right.trans inf_le_left)
          (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelationSection_mem,namedRelationSection_mem,namedAtomicRestrictTests_pair]
        have hx := (inf_le_right.trans inf_le_left :
          Δ ⊓ e ⊓ ((x ∈ᴮ X) ⊓ (bSet.pair j x ∈ᴮ R)) ≤ x ∈ᴮ X)
        exact le_inf hx (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) hx)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    exact bSet.mem_congr (bSet.bv_symm hSub) bSet.bv_refl
      ((le_inf (inf_le_left.trans (inf_le_left.trans (hR.trans (iInf_le _ j))))
        (inf_le_left.trans inf_le_right)).trans bv_imp_elim)
  · have hSub : Δ ⊓ eᶜ ≤ A ⊆ᴮ (∅ : bSet B) := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedRelationSection_mem,namedAtomicRestrictTests_pair]
      exact ((le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    exact bSet.mem_congr (bSet.subset_ext bSet.empty_subset hSub) bSet.bv_refl
      (inf_le_left.trans (inf_le_left.trans (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))))

/-- Each fixed atomic fiber's selected-index layer is measurable. -/
theorem omegaOne_namedAtomicSelectionLayer_sigma {Γ : B} {X S J R i : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S)
    (hR : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹ (namedRelationSection X R j ∈ᴮ S))
    (hi : Γ ≤ i ∈ᴮ omegaOne) :
    Γ ≤ namedLabelFiber X (namedSelectedAtomicTest X omegaOne J R) i ∈ᴮ S := by
  rw [namedSelectedAtomicTest_eq_earliest]
  exact omegaOne_namedEarliestTestLayer_sigma hS hi (namedAtomicRestrictedSections_sigma hS hR)

private theorem namedAtomicSelectedTest_selected {Γ : B} {X U J R x j : bSet B}
    (h : Γ ≤ bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) : Γ ≤ j ∈ᴮ J := by
  rw [namedSelectedAtomicTest_eq_earliest,namedEarliestTestGraph_pair] at h
  have hR : Γ ≤ bSet.pair j x ∈ᴮ namedAtomicRestrictTests X U J R :=
    h.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  rw [namedAtomicRestrictTests_pair] at hR
  exact hR.trans (inf_le_right.trans inf_le_left)

private def namedAtomicSuccessSections (X U J Y R L i : bSet B) : bSet B :=
  namedPairRelation U X (fun j x =>
    (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ (x ∈ᴮ namedAtomicAgreement X Y L i j))

private theorem namedAtomicSuccessSections_pair (X U J Y R L i j x : bSet B) :
    (bSet.pair j x ∈ᴮ namedAtomicSuccessSections X U J Y R L i) =
      ((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓
        ((bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ (x ∈ᴮ namedAtomicAgreement X Y L i j)) := by
  exact namedPairRelation_mem U X _
    (fun z => bSet.B_ext_inf bSet.B_ext_pair_mem_right
      (by
        intro j k
        change (j =ᴮ k) ⊓ (z ∈ᴮ namedAtomicAgreement X Y L i j) ≤ z ∈ᴮ namedAtomicAgreement X Y L i k
        rw [namedAtomicAgreement_mem,namedAtomicAgreement_mem]
        exact bSet.B_ext_inf bSet.B_ext_const
          (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
            (bSet.B_ext_inf bSet.B_ext_const (labelGraph_index_ext L z y)))) j k))
    (fun _ => bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_mem_left) j x

private theorem namedAtomicPredictor_value (X U J Y R L default x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedAtomicSelectedPredictor X U J Y R L default) =
      ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓
      ((⨆ j : bSet B, (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ labelAt L j x y) ⊔
        ((x ∈ᴮ namedBadUnion X J R)ᶜ ⊓ (y =ᴮ default))) :=
  namedAtomicSelectedPredictor_pair X U J Y R L default x y

/-- The successful section of the actual selected atomic predictor is
measurable, not just conull-correct on strict majorities. -/
theorem omegaOne_namedAtomicFiberSuccess_sigma {Γ : B} {X S J Y R L default i : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S)
    (hCount : Γ ≤ bSet.injects_into J bSet.omega) (hSub : Γ ≤ J ⊆ᴮ omegaOne)
    (hR : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹ (namedRelationSection X R j ∈ᴮ S))
    (hAgree : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ J) ⟹ (namedAtomicAgreement X Y L i j ∈ᴮ S))
    (hDefault : Γ ≤ namedAtomicDefaultAgreement X L i default ∈ᴮ S)
    (hy : Γ ≤ default ∈ᴮ Y) :
    Γ ≤ namedAtomicFiberSuccess X omegaOne J Y R L default i ∈ᴮ S := by
  let U : bSet B := omegaOne
  let Q := namedAtomicSuccessSections X U J Y R L i
  let C := namedBadUnion X J R
  let W := namedBadUnion X J Q
  let M := namedRelativeMeet X (namedRelativeComplement X C) (namedAtomicDefaultAgreement X L i default)
  have hC : Γ ≤ C ∈ᴮ S := by
    apply namedSectionUnion_sigma hS hCount
    apply le_iInf
    intro j
    rw [← deduction]
    exact (le_inf (inf_le_left.trans (hR.trans (iInf_le _ j)))
      (bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right)).trans bv_imp_elim
  have hM := namedRelativeMeet_sigma hS (namedRelativeComplement_sigma hS hC) hDefault
  have hW : Γ ≤ W ∈ᴮ S := by
    apply namedSectionUnion_sigma hS hCount
    apply le_iInf
    intro j
    rw [← deduction]
    let Δ := Γ ⊓ (j ∈ᴮ J)
    let F := namedLabelFiber X (namedSelectedAtomicTest X U J R) j
    let A := namedAtomicAgreement X Y L i j
    have hu : Δ ≤ j ∈ᴮ U := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    have hF : Δ ≤ F ∈ᴮ S := omegaOne_namedAtomicSelectionLayer_sigma
      (inf_le_left.trans hS) (inf_le_left.trans hR) hu
    have hA : Δ ≤ A ∈ᴮ S :=
      (le_inf (inf_le_left.trans (hAgree.trans (iInf_le _ j))) inf_le_right).trans bv_imp_elim
    have he : Δ ≤ namedRelativeMeet X F A =ᴮ namedRelationSection X Q j := by
      apply bSet.subset_ext
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelativeMeet_mem,namedLabelFiber_mem,namedRelationSection_mem,namedAtomicSuccessSections_pair]
        have hx := (inf_le_right.trans inf_le_left :
          Δ ⊓ ((x ∈ᴮ X) ⊓ (((x ∈ᴮ X) ⊓ (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R)) ⊓ (x ∈ᴮ A))) ≤ x ∈ᴮ X)
        exact le_inf hx (le_inf (le_inf (inf_le_left.trans hu) hx)
          (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
            (inf_le_right.trans (inf_le_right.trans inf_le_right))))
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelativeMeet_mem,namedLabelFiber_mem,namedRelationSection_mem,namedAtomicSuccessSections_pair]
        exact le_inf (inf_le_right.trans inf_le_left)
          (le_inf (le_inf (inf_le_right.trans inf_le_left)
            (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
            (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    exact bSet.mem_congr he bSet.bv_refl (namedRelativeMeet_sigma (inf_le_left.trans hS) hF hA)
  have hMemM (x : bSet B) : (x ∈ᴮ M) = ((x ∈ᴮ X) ⊓ (x ∈ᴮ C)ᶜ) ⊓ labelAt L i x default := by
    unfold M
    rw [namedRelativeMeet_mem,namedRelativeComplement_mem,namedAtomicDefaultAgreement_mem]
    let A := x ∈ᴮ X
    let b := (x ∈ᴮ C)ᶜ
    let c := labelAt L i x default
    change A ⊓ ((A ⊓ b) ⊓ (A ⊓ c)) = (A ⊓ b) ⊓ c
    calc
      _ = ((A ⊓ A) ⊓ (A ⊓ b)) ⊓ c := by ac_rfl
      _ = (A ⊓ b) ⊓ c := by rw [inf_idem,← inf_assoc A A b,inf_idem]
  have hPoint (x : bSet B) :
      Γ ⊓ (x ∈ᴮ namedAtomicFiberSuccess X U J Y R L default i) = Γ ⊓ ((x ∈ᴮ W) ⊔ (x ∈ᴮ M)) := by
    rw [namedAtomicFiberSuccess_mem,inf_iSup_eq',inf_iSup_eq',inf_sup_left]
    apply le_antisymm
    · apply iSup_le
      intro y
      rw [namedAtomicPredictor_value]
      let T := (⨆ j : bSet B, (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ labelAt L j x y)
      let Qd := ((x ∈ᴮ C)ᶜ ⊓ (y =ᴮ default))
      let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ ((y ∈ᴮ Y) ⊓ (labelAt L i x y ⊓ (((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ (T ⊔ Qd)))))
      change Δ ≤ _
      have hx : Δ ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
      have hY : Δ ≤ y ∈ᴮ Y := inf_le_right.trans (inf_le_right.trans inf_le_left)
      have hLy : Δ ≤ labelAt L i x y := inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
      have hT : Δ ≤ T ⊔ Qd := inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
      refine (le_inf le_rfl hT).trans ?_
      rw [inf_sup_left]
      apply sup_le
      · change Δ ⊓ (⨆ j : bSet B, (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ labelAt L j x y) ≤ _
        rw [inf_iSup_eq']
        apply iSup_le
        intro j
        apply le_sup_of_le_left
        apply le_inf (inf_le_left.trans inf_le_left)
        rw [namedBadUnion_mem]
        apply le_inf (inf_le_left.trans hx)
        apply le_iSup_of_le j
        have hj := namedAtomicSelectedTest_selected (show
          Δ ⊓ ((bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ labelAt L j x y) ≤
            bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R from inf_le_right.trans inf_le_left)
        refine le_inf hj ?_
        rw [namedAtomicSuccessSections_pair,namedAtomicAgreement_mem]
        exact le_inf (le_inf (bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hSub)) hj)
          (inf_le_left.trans hx)) (le_inf (inf_le_right.trans inf_le_left)
          (le_inf (inf_le_left.trans hx) (le_iSup_of_le y (le_inf (inf_le_left.trans hY)
            (le_inf (inf_le_left.trans hLy) (inf_le_right.trans inf_le_right))))))
      · apply le_sup_of_le_right
        apply le_inf (inf_le_left.trans inf_le_left)
        rw [hMemM]
        exact le_inf (le_inf (inf_le_left.trans hx) (inf_le_right.trans inf_le_left))
          ((le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans hLy)).trans
            (bSet.B_ext_pair_mem_right y default))
    · apply sup_le
      · rw [namedBadUnion_mem,inf_iSup_eq',inf_iSup_eq']
        apply iSup_le
        intro j
        rw [namedAtomicSuccessSections_pair,namedAtomicAgreement_mem]
        let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ ((j ∈ᴮ J) ⊓ (((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓
          ((bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓ ((x ∈ᴮ X) ⊓
            ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (labelAt L i x y ⊓ labelAt L j x y))))))
        have hY : Δ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (labelAt L i x y ⊓ labelAt L j x y) :=
          inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
            (inf_le_right.trans inf_le_right))))
        have hX : Δ ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
        have hj : Δ ≤ bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R :=
          inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        refine (le_inf le_rfl hY).trans ?_
        rw [inf_iSup_eq']
        apply iSup_le
        intro y
        apply le_iSup_of_le y
        rw [namedAtomicPredictor_value]
        let Θ := Δ ⊓ ((y ∈ᴮ Y) ⊓ (labelAt L i x y ⊓ labelAt L j x y))
        have hx : Θ ≤ x ∈ᴮ X := inf_le_left.trans hX
        have hy : Θ ≤ y ∈ᴮ Y := inf_le_right.trans inf_le_left
        exact le_inf (inf_le_left.trans inf_le_left) (le_inf hx (le_inf hy
          (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left)) (le_inf (le_inf hx hy)
            ((le_iSup_of_le j (le_inf (inf_le_left.trans hj) (inf_le_right.trans
              (inf_le_right.trans inf_le_right)))).trans le_sup_left)))))
      · rw [hMemM]
        apply le_iSup_of_le default
        rw [namedAtomicPredictor_value]
        have hx := (inf_le_right.trans (inf_le_left.trans inf_le_left) :
          Γ ⊓ (((x ∈ᴮ X) ⊓ (x ∈ᴮ C)ᶜ) ⊓ labelAt L i x default) ≤ x ∈ᴮ X)
        have hD := (inf_le_left.trans hy :
          Γ ⊓ (((x ∈ᴮ X) ⊓ (x ∈ᴮ C)ᶜ) ⊓ labelAt L i x default) ≤ default ∈ᴮ Y)
        exact le_inf inf_le_left (le_inf hx (le_inf hD (le_inf (inf_le_right.trans inf_le_right)
          (le_inf (le_inf hx hD) ((le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
            bSet.bv_refl).trans le_sup_right)))))
  have he : Γ ≤ namedUnion₂ W M =ᴮ namedAtomicFiberSuccess X U J Y R L default i := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedUnion₂_mem,← hPoint]
      exact inf_le_right
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedUnion₂_mem,hPoint]
      exact inf_le_right
  exact bSet.mem_congr he bSet.bv_refl (namedUnion₂_sigma hS hW hM)

#print axioms omegaOne_namedAtomicSelectionLayer_sigma
#print axioms omegaOne_namedAtomicFiberSuccess_sigma

end A4CH


