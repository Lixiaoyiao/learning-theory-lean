import A4NamedCirclePrefixRule

/-! Local congruence of the decisions and names used in the prefix learner. -/

open LeanPapers.DirectSums.Risk A4RationalCovers Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

def GuardAgreement {I : Type} (Γ a b : B I) : Prop := Γ ⊓ a = Γ ⊓ b

namespace GuardAgreement

theorem intro_le {I : Type} {Γ a b : B I} (h₁ : Γ ⊓ a ≤ b) (h₂ : Γ ⊓ b ≤ a) : GuardAgreement Γ a b :=
  le_antisymm (le_inf inf_le_left h₁) (le_inf inf_le_left h₂)

theorem to_right {I : Type} {Γ a b : B I} (h : GuardAgreement Γ a b) : Γ ⊓ a ≤ b :=
  h.le.trans inf_le_right

theorem to_left {I : Type} {Γ a b : B I} (h : GuardAgreement Γ a b) : Γ ⊓ b ≤ a :=
  h.ge.trans inf_le_right

theorem mono {I : Type} {Γ Δ a b : B I} (hΔ : Δ ≤ Γ) (h : GuardAgreement Γ a b) : GuardAgreement Δ a b :=
  intro_le ((inf_le_inf_right _ hΔ).trans h.to_right) ((inf_le_inf_right _ hΔ).trans h.to_left)

theorem compl {I : Type} {Γ a b : B I} (h : GuardAgreement Γ a b) : GuardAgreement Γ aᶜ bᶜ := by
  apply intro_le
  · apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h.to_left)
      (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
  · apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h.to_right)
      (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le

theorem inf {I : Type} {Γ a a' b b' : B I}
    (ha : GuardAgreement Γ a a') (hb : GuardAgreement Γ b b') : GuardAgreement Γ (a ⊓ b) (a' ⊓ b') :=
  intro_le
    (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans ha.to_right)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans hb.to_right))
    (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans ha.to_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans hb.to_left))

theorem sup {I : Type} {Γ a a' b b' : B I}
    (ha : GuardAgreement Γ a a') (hb : GuardAgreement Γ b b') : GuardAgreement Γ (a ⊔ b) (a' ⊔ b') := by
  unfold GuardAgreement at *
  rw [inf_sup_left,inf_sup_left,ha,hb]

theorem iSup {I : Type} {J : Type} {Γ : B I} {a b : J → B I} (h : ∀ j, GuardAgreement Γ (a j) (b j)) :
    GuardAgreement Γ (⨆ j, a j) (⨆ j, b j) := by
  unfold GuardAgreement at *
  simp only [inf_iSup_eq']
  exact iSup_congr h

theorem of_ext {I : Type} {Γ : B I} {x y : Name I} {P : Name I → B I} (h : Γ ≤ x =ᴮ y)
    (hP : bSet.B_ext P) : GuardAgreement Γ (P x) (P y) :=
  intro_le ((inf_le_inf_right _ h).trans (hP x y)) ((inf_le_inf_right _ (bSet.bv_symm h)).trans (hP y x))

theorem name_eq {I : Type} {Γ : B I} {x y x' y' : Name I}
    (hx : Γ ≤ x =ᴮ x') (hy : Γ ≤ y =ᴮ y') : GuardAgreement Γ (x =ᴮ y) (x' =ᴮ y') :=
  intro_le
    (bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hx)) (bSet.bv_trans inf_le_right (inf_le_left.trans hy)))
    (bSet.bv_trans (inf_le_left.trans hx) (bSet.bv_trans inf_le_right (bSet.bv_symm (inf_le_left.trans hy))))

end GuardAgreement

theorem chooseCircleName_congr {I : Type} {Γ a b : B I} {u u' v v' : Name I}
    (he : GuardAgreement Γ a b) (hu : Γ ≤ u =ᴮ u') (hv : Γ ≤ v =ᴮ v') :
    Γ ≤ chooseCircleName a u v =ᴮ chooseCircleName b u' v' := by
  apply guarded_cases (e := a)
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _))
      (bSet.bv_trans (inf_le_left.trans hu) (bSet.bv_symm (he.to_right.trans (chooseCircleName_true _ _ _))))
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _))
      (bSet.bv_trans (inf_le_left.trans hv) (bSet.bv_symm (he.compl.to_right.trans (chooseCircleName_false _ _ _))))

theorem chooseCircleName_mem {I : Type} {Γ a : B I} {u v X : Name I}
    (hu : Γ ≤ u ∈ᴮ X) (hv : Γ ≤ v ∈ᴮ X) : Γ ≤ chooseCircleName a u v ∈ᴮ X := by
  apply guarded_cases (e := a)
  · exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (chooseCircleName_true _ _ _))) bSet.bv_refl
      (inf_le_left.trans hu)
  · exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (chooseCircleName_false _ _ _))) bSet.bv_refl
      (inf_le_left.trans hv)

theorem circleSubName_congr {I : Type} {Γ : B I} {x x' y y' : Name I}
    (hx : Γ ≤ x =ᴮ x') (hy : Γ ≤ y =ᴮ y')
    (hX : Γ ≤ x' ∈ᴮ circleParamSpace I) (hY : Γ ≤ y' ∈ᴮ circleParamSpace I) :
    Γ ≤ circleSubName x y =ᴮ circleSubName x' y' := by
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hX
  obtain ⟨g,hg,hG⟩ := exists_circleParamReading hY
  exact bSet.bv_trans (circleSubName_exact x y f g hf hg (bSet.bv_trans hx hF) (bSet.bv_trans hy hG))
    (bSet.bv_symm (circleSubName_exact x' y' f g hf hg hF hG))

structure NamedCircleSignal.Agrees {I : Type} (Γ : B I) (o z : NamedCircleSignal I) : Prop where
  recognized : GuardAgreement Γ o.recognized z.recognized
  constant : GuardAgreement Γ o.recognizedConstant z.recognizedConstant
  recognizedPoint : Γ ≤ o.recognizedPoint =ᴮ z.recognizedPoint
  recorded : GuardAgreement Γ o.recorded z.recorded
  inputPoint : Γ ≤ o.inputPoint =ᴮ z.inputPoint
  outputPoint : Γ ≤ o.outputPoint =ᴮ z.outputPoint

structure NamedCircleSignal.PointsTyped {I : Type} (Γ : B I) (o : NamedCircleSignal I) : Prop where
  recognizedPoint : Γ ≤ o.recognizedPoint ∈ᴮ circleParamSpace I
  inputPoint : Γ ≤ o.inputPoint ∈ᴮ circleParamSpace I
  outputPoint : Γ ≤ o.outputPoint ∈ᴮ circleParamSpace I

theorem sharedPrefixHit_congr {I : Type} {r : ℕ} {Γ : B I} (orderRel : Name I) {o z : Fin r → NamedCircleSignal I}
    (h : ∀ i, (o i).Agrees Γ (z i)) {p q : Name I} (hEq : Γ ≤ p =ᴮ q) :
    GuardAgreement Γ (sharedPrefixHit orderRel o p) (sharedPrefixHit orderRel z q) := by
  apply GuardAgreement.iSup
  intro i
  exact ((h i).recognized.inf (h i).constant).inf
    (GuardAgreement.of_ext (bSet.pair_congr (h i).recognizedPoint hEq) bSet.B_ext_mem_left)

theorem prefixRecoveredTarget_congr {I : Type} {r : ℕ} {Γ : B I} (orderRel : Name I) {o z : Fin r → NamedCircleSignal I}
    (h : ∀ i, (o i).Agrees Γ (z i)) (i : Fin r) (fallback : Name I) (hType : (z i).PointsTyped Γ) :
    Γ ≤ prefixRecoveredTarget orderRel o i fallback =ᴮ prefixRecoveredTarget orderRel z i fallback := by
  unfold prefixRecoveredTarget NamedCircleSignal.knownTarget
  apply chooseCircleName_congr (h i).recognized
  · exact chooseCircleName_congr (h i).constant (circleTargetName_congr true (h i).recognizedPoint)
      (circleTargetName_congr false (h i).recognizedPoint)
  · apply chooseCircleName_congr (h i).recorded _ bSet.bv_refl
    exact chooseCircleName_congr (sharedPrefixHit_congr orderRel h (h i).outputPoint)
      (circleTargetName_congr true (h i).outputPoint)
      (circleTargetName_congr false (circleSubName_congr (h i).outputPoint (h i).inputPoint hType.outputPoint hType.inputPoint))

def fullCircleTargetCarrier (I : Type) : Name I := markedCircleTargetCarrier (circleParamSpace I)

theorem circleTargetName_mem_full {I : Type} {Γ : B I} (c : Bool) {p : Name I}
    (hp : Γ ≤ p ∈ᴮ circleParamSpace I) : Γ ≤ circleTargetName c p ∈ᴮ fullCircleTargetCarrier I := by
  cases c with
  | true => exact constantTarget_mem _ _ hp
  | false => exact translationTarget_mem _ _ hp

theorem prefixRecoveredTarget_mem_full {I : Type} {r : ℕ} {Γ : B I} (orderRel : Name I)
    (o : Fin r → NamedCircleSignal I) (i : Fin r) (fallback : Name I) (hType : (o i).PointsTyped Γ)
    (hF : Γ ≤ fallback ∈ᴮ fullCircleTargetCarrier I) : Γ ≤ prefixRecoveredTarget orderRel o i fallback ∈ᴮ fullCircleTargetCarrier I := by
  unfold prefixRecoveredTarget NamedCircleSignal.knownTarget
  apply chooseCircleName_mem
  · exact chooseCircleName_mem (circleTargetName_mem_full true hType.recognizedPoint)
      (circleTargetName_mem_full false hType.recognizedPoint)
  · apply chooseCircleName_mem _ hF
    exact chooseCircleName_mem (circleTargetName_mem_full true hType.outputPoint)
      (circleTargetName_mem_full false (le_top.trans (circleSubName_mem _ _)))

/-- Recognition of a true constant certifies its tag and its actual
parameter, rather than only the combined target name. -/
theorem namedCircleSignal_recognized_constant {I : Type} {Γ : B I} {o : NamedCircleSignal I} {p : Name I}
    (hFit : o.Fits Γ true p) : Γ ⊓ o.recognized ≤ o.recognizedConstant ⊓ (o.recognizedPoint =ᴮ p) := by
  let Δ := Γ ⊓ o.recognized
  have hC : Δ ≤ o.recognizedConstant := by
    rw [← compl_compl o.recognizedConstant]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Θ := Δ ⊓ o.recognizedConstantᶜ
    have hKnown : Θ ≤ o.knownTarget =ᴮ circleTargetName true p := inf_le_left.trans hFit.known
    have hChosen : Θ ≤ o.knownTarget =ᴮ circleTargetName false o.recognizedPoint :=
      inf_le_right.trans (chooseCircleName_false _ _ _)
    have hTags : Θ ≤ (bSet.of_nat 1 : Name I) =ᴮ bSet.of_nat 0 :=
      (bSet.pair_eq_pair_iff.mp (show Θ ≤ tagged 1 o.recognizedPoint =ᴮ tagged 0 p from
        bSet.bv_trans (bSet.bv_symm hChosen) hKnown)).1
    exact hTags.trans_eq (bSet.of_nat_inj' (by decide))
  have hChosen : Δ ≤ o.knownTarget =ᴮ circleTargetName true o.recognizedPoint :=
    hC.trans (chooseCircleName_true _ _ _)
  have hP : Δ ≤ o.recognizedPoint =ᴮ p :=
    (bSet.pair_eq_pair_iff.mp (show Δ ≤ tagged 0 o.recognizedPoint =ᴮ tagged 0 p from
      bSet.bv_trans (bSet.bv_symm hChosen) hFit.known)).2
  exact le_inf hC hP

private abbrev CircleCoordinates := (PSet.card_ex (Cardinal.aleph 2)).Type

/-- Recognition of the maximum constant puts each earlier actual constant
in the shared prefix on the same condition. -/
theorem sharedPrefixHit_of_recognized_constant {r : ℕ} (o : Fin r → NamedCircleSignal CircleCoordinates)
    (j : Fin r) (a b : smallLebesgueCutFamily.type) (hRank : smallLebesgueCutRank a ≤ smallLebesgueCutRank b)
    {Γ : B CircleCoordinates} {p q : Name CircleCoordinates}
    (hFit : (o j).Fits Γ true p) (hId : Γ ≤ (o j).recognized)
    (hp : Γ ≤ p =ᴮ smallLebesgueCutFamily.func b) (hq : Γ ≤ q =ᴮ smallLebesgueCutFamily.func a) :
    Γ ≤ sharedPrefixHit smallLebesgueCutPrefixRelation o q := by
  have hC := (le_inf le_rfl hId).trans (namedCircleSignal_recognized_constant hFit)
  have hHit := sharedPrefixHit_of_identified_rank o j a b hRank (le_inf hId (hC.trans inf_le_left))
    (bSet.bv_trans (hC.trans inf_le_right) hp)
  have hExt : bSet.B_ext (sharedPrefixHit smallLebesgueCutPrefixRelation o) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
  exact (le_inf (bSet.bv_symm hq) hHit).trans (hExt _ _)

#print axioms chooseCircleName_congr
#print axioms circleSubName_congr
#print axioms prefixRecoveredTarget_congr

end A4MarkedCircle
