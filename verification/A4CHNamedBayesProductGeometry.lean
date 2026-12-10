import A4CHNamedBayesPatternGeometry

/-! Actual product point readings identify the finite rectangle
partition with the named recoded equality partition. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

structure NamedIidPatternReading (Γ : B) (r : ℕ) (Z obs lab : bSet B)
    (baseZ baseObs baseLab : Fin r → bSet B) (t : Fin r → Θ → bSet B) (z' : bSet B) where
  point : Fin r → bSet B
  observation : Fin r → Θ → bSet B
  label : Fin r → Θ → bSet B
  jointPoint : Γ ≤ z' ∈ᴮ Z
  basePoint : ∀ i, Γ ≤ point i ∈ᴮ baseZ i
  baseObsFunc : ∀ i, Γ ≤ bSet.is_func (baseObs i)
  baseLabFunc : ∀ i, Γ ≤ bSet.is_func (baseLab i)
  jointObsFunc : Γ ≤ bSet.is_func obs
  jointLabFunc : Γ ≤ bSet.is_func lab
  baseObsValue : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (point i)) (observation i θ) ∈ᴮ baseObs i
  baseLabValue : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (point i)) (label i θ) ∈ᴮ baseLab i
  jointObsValue : ∀ θ : Fin r → Θ,
    Γ ≤ bSet.pair (bSet.pair (atomicTupleName r (fun i => t i (θ i))) z')
      (atomicTupleName r (fun i => observation i (θ i))) ∈ᴮ obs
  jointLabValue : ∀ θ : Fin r → Θ,
    Γ ≤ bSet.pair (bSet.pair (atomicTupleName r (fun i => t i (θ i))) z')
      (atomicTupleName r (fun i => label i (θ i))) ∈ᴮ lab

namespace NamedIidPatternReading

variable {Γ Δ : B} {r : ℕ} {Z obs lab z' : bSet B} {baseZ baseObs baseLab : Fin r → bSet B}
variable {t : Fin r → Θ → bSet B}
variable (R : NamedIidPatternReading Γ r Z obs lab baseZ baseObs baseLab t z')

def on (h : Δ ≤ Γ) : NamedIidPatternReading Δ r Z obs lab baseZ baseObs baseLab t z' where
  point := R.point
  observation := R.observation
  label := R.label
  jointPoint := h.trans R.jointPoint
  basePoint i := h.trans (R.basePoint i)
  baseObsFunc i := h.trans (R.baseObsFunc i)
  baseLabFunc i := h.trans (R.baseLabFunc i)
  jointObsFunc := h.trans R.jointObsFunc
  jointLabFunc := h.trans R.jointLabFunc
  baseObsValue i θ := h.trans (R.baseObsValue i θ)
  baseLabValue i θ := h.trans (R.baseLabValue i θ)
  jointObsValue θ := h.trans (R.jointObsValue θ)
  jointLabValue θ := h.trans (R.jointLabValue θ)

def inCylinder (p : Fin r → BayesPattern Θ) : B :=
  ⨅ i, R.point i ∈ᴮ namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i)

def inJoint (_reading : NamedIidPatternReading Γ r Z obs lab baseZ baseObs baseLab t z')
    (q : BayesPattern (Fin r → Θ)) : B :=
  z' ∈ᴮ namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) q

omit [Fintype Θ] in
theorem cylinder_le_recoded (p : Fin r → BayesPattern Θ) :
    Γ ⊓ R.inCylinder p ≤ R.inJoint (iidBayesPattern r p) := by
  let S := R.on (inf_le_left : Γ ⊓ R.inCylinder p ≤ Γ)
  exact namedBayesPattern_iid_mem r baseZ baseObs baseLab t S.observation S.label S.point p
    (fun i => inf_le_right.trans (iInf_le _ i)) S.baseObsFunc S.baseLabFunc S.baseObsValue S.baseLabValue
    Z obs lab z' S.jointPoint S.jointObsFunc S.jointLabFunc S.jointObsValue S.jointLabValue

theorem cover_valid :
    Γ ≤ ⨆ p : {p : Fin r → BayesPattern Θ // ∀ i, (p i).Valid}, R.inCylinder p.val :=
  namedIidPattern_cover_valid r baseZ baseObs baseLab t R.observation R.label R.point
    R.basePoint R.baseObsFunc R.baseLabFunc R.baseObsValue R.baseLabValue

omit [Fintype Θ] in
private theorem no_two_joint_patterns {p q : BayesPattern (Fin r → Θ)} (h : p ≠ q) :
    R.inJoint p ⊓ R.inJoint q ≤ (⊥ : B) := by
  have hAt := (namedBayesPattern_disjoint Z obs lab
    (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) h).trans (iInf_le _ z')
  exact (le_inf (le_top.trans hAt) le_rfl).trans bv_imp_elim

/-- No positive condition at the given point realizes a joint equality
pattern without a valid coordinate preimage. -/
theorem missing_joint_eq_bot (q : BayesPattern (Fin r → Θ))
    (h : ¬ ∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) :
    Γ ⊓ R.inJoint q = ⊥ := by
  apply le_bot_iff.mp
  refine (le_inf le_rfl (inf_le_left.trans R.cover_valid)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  let D := (Γ ⊓ R.inJoint q) ⊓ R.inCylinder p.val
  have hD : D ≤ Γ ⊓ R.inCylinder p.val := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hne : iidBayesPattern r p.val ≠ q := fun he => h ⟨p.val,p.property,he⟩
  exact (le_inf (hD.trans (R.cylinder_le_recoded p.val)) (inf_le_left.trans inf_le_right)).trans
    (R.no_two_joint_patterns hne)

theorem recoded_eq_cylinder (p : Fin r → BayesPattern Θ) (hp : ∀ i, (p i).Valid) :
    Γ ⊓ R.inJoint (iidBayesPattern r p) = Γ ⊓ R.inCylinder p := by
  apply le_antisymm _ (le_inf inf_le_left (R.cylinder_le_recoded p))
  have hCover := R.cover_valid
  refine (le_inf le_rfl (inf_le_left.trans hCover)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro q
  let D := (Γ ⊓ R.inJoint (iidBayesPattern r p)) ⊓ R.inCylinder q.val
  by_cases he : iidBayesPattern r q.val = iidBayesPattern r p
  · have hqp := iidBayesPattern_injOn_valid r q.property hp he
    exact le_inf (inf_le_left.trans inf_le_left) (by rw [← hqp]; exact inf_le_right)
  · exact ((le_inf ((le_inf (inf_le_left.trans inf_le_left : D ≤ Γ) inf_le_right).trans
      (R.cylinder_le_recoded q.val)) (inf_le_left.trans inf_le_right)).trans
        (R.no_two_joint_patterns he)).trans bot_le

end NamedIidPatternReading

#print axioms NamedIidPatternReading.missing_joint_eq_bot
#print axioms NamedIidPatternReading.recoded_eq_cylinder

end A4CH
