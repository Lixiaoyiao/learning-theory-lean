import A4CHNamedIidSplitCylinders
import A4CHNamedScoreSup

/-! Actual finite Bayes-pattern cells on the separately grouped
training and test tuple carrier. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

def HasNamedIidSplitPatternReadings (Γ : B) (r : ℕ) (Z obs lab : bSet B)
    (baseZ baseObs baseLab : Fin r → bSet B) (t : Fin r → Θ → bSet B) : Prop :=
  ∀ z : bSet B, ∃ R : NamedIidPatternReading (Γ ⊓ (z ∈ᴮ Z)) r Z obs lab baseZ baseObs baseLab t z,
    ∃ a c : Fin r → bSet B,
      (Γ ⊓ (z ∈ᴮ Z) ≤ z =ᴮ namedSplitTuple r a c) ∧
      (∀ i, Γ ⊓ (z ∈ᴮ Z) ≤ R.point i =ᴮ bSet.pair (a i) (c i))

abbrev namedSplitPatternCylinder (r : ℕ) (Z : bSet B) (baseZ baseObs baseLab : Fin r → bSet B)
    (t : Fin r → Θ → bSet B) (p : Fin r → BayesPattern Θ) : bSet B :=
  namedSplitCylinder r Z (fun i => namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i))

namespace HasNamedIidSplitPatternReadings

variable {Γ : B} {r : ℕ} {Z obs lab : bSet B} {baseZ baseObs baseLab : Fin r → bSet B}
variable {t : Fin r → Θ → bSet B}

omit [Fintype Θ] in
private theorem local_mem_eq {D : B} {x y U : bSet B} (he : D ≤ x =ᴮ y) :
    D ⊓ (x ∈ᴮ U) = D ⊓ (y ∈ᴮ U) := by
  exact le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl inf_le_right))

omit [Fintype Θ] in
private theorem cylinder_mem_on (z : bSet B)
    (R : NamedIidPatternReading (Γ ⊓ (z ∈ᴮ Z)) r Z obs lab baseZ baseObs baseLab t z)
    (a c : Fin r → bSet B)
    (hz : Γ ⊓ (z ∈ᴮ Z) ≤ z =ᴮ namedSplitTuple r a c)
    (hr : ∀ i, Γ ⊓ (z ∈ᴮ Z) ≤ R.point i =ᴮ bSet.pair (a i) (c i))
    (p : Fin r → BayesPattern Θ) :
    Γ ⊓ (z ∈ᴮ namedSplitPatternCylinder r Z baseZ baseObs baseLab t p) =
      (Γ ⊓ (z ∈ᴮ Z)) ⊓ R.inCylinder p := by
  let D := Γ ⊓ (z ∈ᴮ Z)
  let E (i : Fin r) := namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i)
  let W := namedSplitCylinder r Z E
  let x := namedSplitTuple r a c
  have hSub : Γ ⊓ (z ∈ᴮ W) ≤ z ∈ᴮ Z := (inf_le_right.trans_eq (namedSplitCylinder_mem r Z E z)).trans inf_le_left
  have hx : D ≤ x ∈ᴮ Z := bSet.mem_congr hz bSet.bv_refl inf_le_right
  change Γ ⊓ (z ∈ᴮ W) = D ⊓ _
  calc
    _ = D ⊓ (z ∈ᴮ W) := by unfold D; rw [inf_right_comm,inf_eq_left.mpr hSub]
    _ = D ⊓ (x ∈ᴮ W) := local_mem_eq hz
    _ = D ⊓ ⨅ i, bSet.pair (a i) (c i) ∈ᴮ E i := by
      rw [namedSplitCylinder_mem_namedSplitTuple,← inf_assoc,inf_eq_left.mpr hx]
    _ = _ := inf_iInf_of_local_eq (fun i => (local_mem_eq (hr i) (U := E i)).symm)

set_option maxHeartbeats 1300000 in
/-- The recoded joint equality cell is literally the reindexed valid
cylinder on the separate training and test tuple carrier. -/
theorem cylinder_eq_cell (h : HasNamedIidSplitPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (p : Fin r → BayesPattern Θ) (hp : ∀ i, (p i).Valid) :
    Γ ≤ namedSplitPatternCylinder r Z baseZ baseObs baseLab t p =ᴮ
      namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) (iidBayesPattern r p) := by
  apply namedSet_eq_of_pointwise_iff
  intro z
  obtain ⟨R,a,c,hz,hr⟩ := h z
  have hSub : R.inJoint (iidBayesPattern r p) ≤ z ∈ᴮ Z :=
    bSet.mem_of_mem_subset (le_top.trans (namedBayesPattern_subset _ _ _ _ _)) le_rfl
  exact (cylinder_mem_on z R a c hz hr p).trans
    ((R.recoded_eq_cylinder p hp).symm.trans (by rw [inf_assoc,inf_eq_right.mpr hSub]; rfl))

/-- A pattern which does not come from a tuple of valid component
patterns is an empty event in the actual split experiment. -/
theorem missing_eq_empty (h : HasNamedIidSplitPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (q : BayesPattern (Fin r → Θ))
    (hq : ¬ ∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) :
    Γ ≤ namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) q =ᴮ
      (∅ : bSet B) := by
  apply namedSet_eq_of_pointwise_iff
  intro z
  obtain ⟨R,_⟩ := h z
  have hSub : R.inJoint q ≤ z ∈ᴮ Z :=
    bSet.mem_of_mem_subset (le_top.trans (namedBayesPattern_subset _ _ _ _ _)) le_rfl
  have hz : Γ ⊓ R.inJoint q = ⊥ := by
    rw [← (R.missing_joint_eq_bot q hq),inf_assoc,inf_eq_right.mpr hSub]
  exact hz.trans
    (le_antisymm ((inf_le_right : Γ ⊓ (z ∈ᴮ (∅ : bSet B)) ≤ _).trans (bSet.bot_of_mem_empty le_rfl)) bot_le).symm

omit [Fintype Θ] in
/-- A split-coordinate cylinder with any invalid component is empty. -/
theorem invalid_eq_empty (h : HasNamedIidSplitPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (p : Fin r → BayesPattern Θ) (hp : ¬ ∀ i, (p i).Valid) :
    Γ ≤ namedSplitPatternCylinder r Z baseZ baseObs baseLab t p =ᴮ (∅ : bSet B) := by
  apply namedSet_eq_of_pointwise_iff
  intro z
  obtain ⟨R,a,c,hz,hr⟩ := h z
  rw [cylinder_mem_on z R a c hz hr p]
  let D := (Γ ⊓ (z ∈ᴮ Z)) ⊓ R.inCylinder p
  have hD : D ≤ Γ ⊓ (z ∈ᴮ Z) := inf_le_left
  have he : D = ⊥ := by
    by_contra hn
    apply hp
    intro i
    exact namedBayesPattern_valid hn (baseZ i) (baseObs i) (baseLab i) (t i) (p i)
      (R.point i) (R.observation i) (R.label i) (inf_le_right.trans (iInf_le _ i))
      (hD.trans (R.baseObsFunc i)) (hD.trans (R.baseLabFunc i))
      (fun j => hD.trans (R.baseObsValue i j)) (fun j => hD.trans (R.baseLabValue i j))
  exact he.trans
    (le_antisymm ((inf_le_right : Γ ⊓ (z ∈ᴮ (∅ : bSet B)) ≤ _).trans (bSet.bot_of_mem_empty le_rfl)) bot_le).symm

end HasNamedIidSplitPatternReadings

#print axioms HasNamedIidSplitPatternReadings.cylinder_eq_cell
#print axioms HasNamedIidSplitPatternReadings.missing_eq_empty
#print axioms HasNamedIidSplitPatternReadings.invalid_eq_empty

end A4CH
