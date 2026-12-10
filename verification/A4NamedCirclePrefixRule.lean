import A4NamedCircleOperations
import A4NamedCircleLabels
import A4NamedSmallCutPrefixes

/-! The marked-circle shared-prefix decision on actual Boolean-valued names. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The information extracted from one labeled column. Boolean guards permit
the status and type of recognition to vary with the forcing sample. -/
structure NamedCircleSignal (I : Type) where
  recognized : B I
  recognizedConstant : B I
  recognizedPoint : Name I
  recorded : B I
  inputPoint : Name I
  outputPoint : Name I

def circleTargetName {I : Type} (constant : Bool) (p : Name I) : Name I :=
  tagged (if constant then 0 else 1) p

def NamedCircleSignal.knownTarget {I : Type} (o : NamedCircleSignal I) : Name I :=
  chooseCircleName o.recognizedConstant (circleTargetName true o.recognizedPoint) (circleTargetName false o.recognizedPoint)

def sharedPrefixHit {I : Type} {r : ℕ} (orderRel : Name I) (o : Fin r → NamedCircleSignal I) (p : Name I) : B I :=
  ⨆ i : Fin r, ((o i).recognized ⊓ (o i).recognizedConstant) ⊓
    (bSet.pair (o i).recognizedPoint p ∈ᴮ orderRel)

def truePrefixHit {I : Type} {r : ℕ} (orderRel : Name I) (kind : Fin r → Bool) (target : Fin r → Name I)
    (p : Name I) : B I :=
  ⨆ i : Fin r, if kind i then (bSet.pair (target i) p ∈ᴮ orderRel) else ⊥

/-- Use the identified target where present. In an ambiguous column the
shared prefix decides whether the observed label is a constant parameter. -/
def prefixRecoveredTarget {I : Type} {r : ℕ} (orderRel : Name I) (o : Fin r → NamedCircleSignal I)
    (i : Fin r) (fallback : Name I) : Name I :=
  chooseCircleName (o i).recognized (o i).knownTarget
    (chooseCircleName (o i).recorded
      (chooseCircleName (sharedPrefixHit orderRel o (o i).outputPoint)
        (circleTargetName true (o i).outputPoint)
        (circleTargetName false (circleSubName (o i).outputPoint (o i).inputPoint))) fallback)

/-- Pointwise realizability of the observed column against its true target. -/
structure NamedCircleSignal.Fits {I : Type} (o : NamedCircleSignal I) (Γ : B I) (c : Bool) (p : Name I) : Prop where
  point_mem : Γ ≤ p ∈ᴮ circleParamSpace I
  known : Γ ⊓ o.recognized ≤ o.knownTarget =ᴮ circleTargetName c p
  observed_input : Γ ⊓ o.recorded ≤ o.inputPoint ∈ᴮ circleParamSpace I
  observed_output : Γ ⊓ o.recorded ≤ o.outputPoint =ᴮ (if c then p else circleAddName o.inputPoint p)

theorem guarded_cases {I : Type} {Γ e q : B I}
    (h₁ : Γ ⊓ e ≤ q) (h₂ : Γ ⊓ eᶜ ≤ q) : Γ ≤ q := by
  rw [← inf_top_eq Γ,← sup_compl_eq_top (x := e),inf_sup_left]
  exact sup_le h₁ h₂

theorem observed_of_not_recognized {I : Type} {Γ a b : B I} (h : Γ ≤ a ⊔ b) : Γ ⊓ aᶜ ≤ b := by
  refine (le_inf le_rfl (inf_le_left.trans h)).trans ?_
  rw [inf_sup_left]
  apply sup_le _ inf_le_right
  have ha : (Γ ⊓ aᶜ) ⊓ a ≤ a ⊓ aᶜ := le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact ha.trans (inf_compl_eq_bot.le.trans bot_le)

theorem circleTargetName_congr {I : Type} {Γ : B I} {p q : Name I} (c : Bool)
    (h : Γ ≤ p =ᴮ q) : Γ ≤ circleTargetName c p =ᴮ circleTargetName c q :=
  bSet.pair_congr bSet.bv_refl h

private theorem sharedPrefixHit_ext {I : Type} {r : ℕ} (orderRel : Name I) (o : Fin r → NamedCircleSignal I) :
    bSet.B_ext (sharedPrefixHit orderRel o) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)

/-- An actually observed shared prefix cannot introduce points beyond the
union of the prefixes of the true constant targets. -/
theorem sharedPrefixHit_le_true {I : Type} {r : ℕ} (orderRel : Name I) (o : Fin r → NamedCircleSignal I)
    (kind : Fin r → Bool) (target : Fin r → Name I) (p : Name I) {Γ : B I}
    (hFit : ∀ i, (o i).Fits Γ (kind i) (target i)) :
    Γ ⊓ sharedPrefixHit orderRel o p ≤ truePrefixHit orderRel kind target p := by
  unfold sharedPrefixHit truePrefixHit
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let Δ := Γ ⊓ (((o i).recognized ⊓ (o i).recognizedConstant) ⊓
    (bSet.pair (o i).recognizedPoint p ∈ᴮ orderRel))
  have hC : Δ ≤ (o i).recognizedConstant := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hTrue := (le_inf (inf_le_left : Δ ≤ Γ) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (hFit i).known
  have hEq := bSet.bv_trans (bSet.bv_symm (hC.trans (chooseCircleName_true _ _ _))) hTrue
  cases hk : kind i with
  | false =>
    have hBad : Δ ≤ (bSet.of_nat 0 : Name I) =ᴮ bSet.of_nat 1 :=
      (bSet.pair_eq_pair_iff.mp (show Δ ≤ tagged 0 (o i).recognizedPoint =ᴮ tagged 1 (target i) by
        simpa only [hk,circleTargetName,Bool.false_eq_true,if_false,if_true] using hEq)).1
    exact (hBad.trans_eq (bSet.of_nat_inj' (by decide))).trans bot_le
  | true =>
    have hPoint : Δ ≤ (o i).recognizedPoint =ᴮ target i :=
      (bSet.pair_eq_pair_iff.mp (show Δ ≤ tagged 0 (o i).recognizedPoint =ᴮ tagged 0 (target i) by
        simpa only [hk,circleTargetName,if_true] using hEq)).2
    apply le_iSup_of_le i
    rw [hk,if_pos rfl]
    exact bSet.mem_congr (bSet.pair_congr hPoint bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right)

/-- Exact named recovery on the good event in the shared-prefix proof. -/
theorem prefixRecoveredTarget_eq {I : Type} {r : ℕ} (orderRel : Name I) (o : Fin r → NamedCircleSignal I)
    (kind : Fin r → Bool) (target : Fin r → Name I) (i : Fin r) (fallback : Name I) {Γ : B I}
    (hFit : ∀ i, (o i).Fits Γ (kind i) (target i)) (hAvailable : Γ ≤ (o i).recognized ⊔ (o i).recorded)
    (hConst : kind i = true → Γ ≤ sharedPrefixHit orderRel o (target i))
    (hTrans : kind i = false → Γ ⊓ (o i).recorded ≤ (truePrefixHit orderRel kind target (o i).outputPoint)ᶜ) :
    Γ ≤ prefixRecoveredTarget orderRel o i fallback =ᴮ circleTargetName (kind i) (target i) := by
  apply guarded_cases (e := (o i).recognized)
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _)) (hFit i).known
  · let Δ := Γ ⊓ (o i).recognizedᶜ
    let hit := sharedPrefixHit orderRel o (o i).outputPoint
    let a := circleTargetName true (o i).outputPoint
    let b := circleTargetName false (circleSubName (o i).outputPoint (o i).inputPoint)
    have hΔ : Δ ≤ (o i).recorded := observed_of_not_recognized hAvailable
    have hR : Δ ≤ Γ ⊓ (o i).recorded := le_inf inf_le_left hΔ
    have hOuter : Δ ≤ prefixRecoveredTarget orderRel o i fallback =ᴮ chooseCircleName hit a b :=
      bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _)) (hΔ.trans (chooseCircleName_true _ _ _))
    cases hk : kind i with
    | true =>
      have hEq := hR.trans (hFit i).observed_output
      rw [hk,if_pos rfl] at hEq
      have hHit : Δ ≤ hit := (le_inf (bSet.bv_symm hEq) (inf_le_left.trans (hConst hk))).trans
        (sharedPrefixHit_ext orderRel o (target i) (o i).outputPoint)
      exact bSet.bv_trans hOuter (bSet.bv_trans (hHit.trans (chooseCircleName_true _ _ _)) (circleTargetName_congr true hEq))
    | false =>
      have hEq := hR.trans (hFit i).observed_output
      simp only [hk,Bool.false_eq_true,if_false] at hEq
      have hHit : Δ ≤ hitᶜ := by
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        have hTrue := (le_inf (inf_le_left.trans (inf_le_left : Δ ≤ Γ)) (inf_le_right : Δ ⊓ hit ≤ hit)).trans
          (sharedPrefixHit_le_true orderRel o kind target _ hFit)
        exact (le_inf hTrue (inf_le_left.trans (hR.trans (hTrans hk)))).trans inf_compl_eq_bot.le
      have hBack := bSet.bv_trans
        (circleSubName_congr_left hEq (le_top.trans (circleAddName_mem _ _)) (hR.trans (hFit i).observed_input))
        (circleSubName_add_cancel (hR.trans (hFit i).observed_input) (inf_le_left.trans (hFit i).point_mem))
      exact bSet.bv_trans hOuter (bSet.bv_trans (hHit.trans (chooseCircleName_false _ _ _)) (circleTargetName_congr false hBack))

private abbrev CircleCoordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev SmallIndex := smallLebesgueCutFamily.type

/-- An identified largest constant forces membership of every earlier true
constant in the shared prefix, using the actual order on the small family. -/
theorem sharedPrefixHit_of_identified_rank {r : ℕ} (o : Fin r → NamedCircleSignal CircleCoordinates)
    (j : Fin r) (a b : SmallIndex) (ha : smallLebesgueCutRank a ≤ smallLebesgueCutRank b)
    {Γ : B CircleCoordinates} (hId : Γ ≤ (o j).recognized ⊓ (o j).recognizedConstant)
    (hPoint : Γ ≤ (o j).recognizedPoint =ᴮ smallLebesgueCutFamily.func b) :
    Γ ≤ sharedPrefixHit smallLebesgueCutPrefixRelation o (smallLebesgueCutFamily.func a) := by
  have hAt := smallLebesgueCutPrefixRelation_order b a
  rw [if_pos ha] at hAt
  exact le_iSup_of_le j (le_inf hId (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hPoint) bSet.bv_refl)
    bSet.bv_refl (le_top.trans_eq hAt.symm)))

#print axioms sharedPrefixHit_le_true
#print axioms prefixRecoveredTarget_eq
#print axioms sharedPrefixHit_of_identified_rank

end A4MarkedCircle
