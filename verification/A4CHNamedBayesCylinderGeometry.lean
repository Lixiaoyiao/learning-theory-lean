import A4CHNamedBayesProductGeometry

/-! The equality partition on a named tuple carrier is the cylinder
partition with empty invalid and unrepresented cells. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

def namedIidCylinder : (r : ℕ) → (Fin r → bSet B) → bSet B
  | 0, _ => ({∅} : bSet B)
  | r+1, E => bSet.prod (E 0) (namedIidCylinder r (E ∘ Fin.succ))

omit [Fintype Θ] in
theorem namedIidCylinder_mem_tuple (r : ℕ) (E z : Fin r → bSet B) :
    (atomicTupleName r z ∈ᴮ namedIidCylinder r E) = ⨅ i, z i ∈ᴮ E i := by
  induction r with
  | zero =>
    rw [iInf_of_empty]
    exact le_antisymm le_top (bSet.mem_singleton_of_eq bSet.bv_refl)
  | succ r ih =>
    change (bSet.pair (z 0) (atomicTupleName r (z ∘ Fin.succ)) ∈ᴮ
      bSet.prod (E 0) (namedIidCylinder r (E ∘ Fin.succ))) = _
    apply le_antisymm
    · obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp
        (show (bSet.pair (z 0) (atomicTupleName r (z ∘ Fin.succ)) ∈ᴮ
          bSet.prod (E 0) (namedIidCylinder r (E ∘ Fin.succ))) ≤ _ from le_rfl)
      have e := bSet.pair_eq_pair_iff.mp he
      have h0 := bSet.mem_congr (bSet.bv_symm e.1) bSet.bv_refl hx
      have hT := (bSet.mem_congr (bSet.bv_symm e.2) bSet.bv_refl hy).trans_eq (ih (E ∘ Fin.succ) (z ∘ Fin.succ))
      exact le_iInf (fun i => Fin.cases h0 (fun j => hT.trans (iInf_le _ j)) i)
    · have h0 := iInf_le (fun i => z i ∈ᴮ E i) 0
      have hT : (⨅ i, z i ∈ᴮ E i) ≤ atomicTupleName r (z ∘ Fin.succ) ∈ᴮ namedIidCylinder r (E ∘ Fin.succ) :=
        (le_iInf (fun j : Fin r => iInf_le (fun i => z i ∈ᴮ E i) j.succ)).trans_eq (ih (E ∘ Fin.succ) (z ∘ Fin.succ)).symm
      exact bSet.prod_mem h0 hT

def namedIidPatternCylinder (r : ℕ) (Z : bSet B) (baseZ baseObs baseLab : Fin r → bSet B)
    (t : Fin r → Θ → bSet B) (p : Fin r → BayesPattern Θ) : bSet B :=
  namedRelativeInter Z Z (namedIidCylinder r (fun i => namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i)))

/-- Every actual product point has a matching tuple reading and graph
values. A separately encoded product can supply this via its reindexing. -/
def HasNamedIidPatternReadings (Γ : B) (r : ℕ) (Z obs lab : bSet B)
    (baseZ baseObs baseLab : Fin r → bSet B) (t : Fin r → Θ → bSet B) : Prop :=
  ∀ z' : bSet B, ∃ R : NamedIidPatternReading (Γ ⊓ (z' ∈ᴮ Z)) r Z obs lab baseZ baseObs baseLab t z',
    Γ ⊓ (z' ∈ᴮ Z) ≤ z' =ᴮ atomicTupleName r R.point

namespace HasNamedIidPatternReadings

variable {Γ : B} {r : ℕ} {Z obs lab : bSet B} {baseZ baseObs baseLab : Fin r → bSet B}
variable {t : Fin r → Θ → bSet B}

omit [Fintype Θ] in
private theorem cylinder_mem_on (z' : bSet B)
    (R : NamedIidPatternReading (Γ ⊓ (z' ∈ᴮ Z)) r Z obs lab baseZ baseObs baseLab t z')
    (hEq : Γ ⊓ (z' ∈ᴮ Z) ≤ z' =ᴮ atomicTupleName r R.point) (p : Fin r → BayesPattern Θ) :
    Γ ⊓ (z' ∈ᴮ namedIidPatternCylinder r Z baseZ baseObs baseLab t p) =
      (Γ ⊓ (z' ∈ᴮ Z)) ⊓ R.inCylinder p := by
  unfold namedIidPatternCylinder
  rw [namedRelativeInter_mem, ← inf_assoc (z' ∈ᴮ Z), inf_idem, ← inf_assoc]
  let A := namedIidCylinder r (fun i => namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i))
  change (Γ ⊓ (z' ∈ᴮ Z)) ⊓ (z' ∈ᴮ A) = _
  have he : ((Γ ⊓ (z' ∈ᴮ Z)) ⊓ (z' ∈ᴮ A)) = (Γ ⊓ (z' ∈ᴮ Z)) ⊓ (atomicTupleName r R.point ∈ᴮ A) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans hEq) bSet.bv_refl inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hEq)) bSet.bv_refl inf_le_right))
  rw [he]
  exact congrArg ((Γ ⊓ (z' ∈ᴮ Z)) ⊓ ·) (namedIidCylinder_mem_tuple r _ R.point)

set_option maxHeartbeats 1500000 in
/-- The named valid rectangle is the same event as its actual recoded
joint equality cell. -/
theorem cylinder_eq_cell (h : HasNamedIidPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (p : Fin r → BayesPattern Θ) (hp : ∀ i, (p i).Valid) :
    Γ ≤ namedIidPatternCylinder r Z baseZ baseObs baseLab t p =ᴮ
      namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) (iidBayesPattern r p) := by
  apply namedSet_eq_of_pointwise_iff
  intro z'
  obtain ⟨R,hR⟩ := h z'
  have hRec := R.recoded_eq_cylinder p hp
  have hSub : R.inJoint (iidBayesPattern r p) ≤ z' ∈ᴮ Z :=
    bSet.mem_of_mem_subset (le_top.trans (namedBayesPattern_subset _ _ _ _ _)) le_rfl
  exact (cylinder_mem_on z' R hR p).trans
    (hRec.symm.trans (by rw [inf_assoc,inf_eq_right.mpr hSub]; rfl))

/-- Every joint equality cell without a valid coordinate preimage is
the empty event. -/
theorem missing_eq_empty (h : HasNamedIidPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (q : BayesPattern (Fin r → Θ))
    (hq : ¬ ∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) :
    Γ ≤ namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i))) q =ᴮ (∅ : bSet B) := by
  apply namedSet_eq_of_pointwise_iff
  intro z'
  obtain ⟨R,_⟩ := h z'
  have hSub : R.inJoint q ≤ z' ∈ᴮ Z :=
    bSet.mem_of_mem_subset (le_top.trans (namedBayesPattern_subset _ _ _ _ _)) le_rfl
  have hz' : Γ ⊓ R.inJoint q = ⊥ := by
    rw [← (R.missing_joint_eq_bot q hq), inf_assoc,inf_eq_right.mpr hSub]
  exact hz'.trans
    (le_antisymm ((inf_le_right : Γ ⊓ (z' ∈ᴮ (∅ : bSet B)) ≤ _).trans (bSet.bot_of_mem_empty le_rfl)) bot_le).symm

omit [Fintype Θ] in
/-- Every rectangle with an invalid coordinate pattern is the empty event. -/
theorem invalid_eq_empty (h : HasNamedIidPatternReadings Γ r Z obs lab baseZ baseObs baseLab t)
    (p : Fin r → BayesPattern Θ) (hp : ¬ ∀ i, (p i).Valid) :
    Γ ≤ namedIidPatternCylinder r Z baseZ baseObs baseLab t p =ᴮ (∅ : bSet B) := by
  apply namedSet_eq_of_pointwise_iff
  intro z'
  obtain ⟨R,hR⟩ := h z'
  rw [cylinder_mem_on z' R hR p]
  let Δ := (Γ ⊓ (z' ∈ᴮ Z)) ⊓ R.inCylinder p
  have hΔ : Δ ≤ Γ ⊓ (z' ∈ᴮ Z) := inf_le_left
  have hz : Δ = ⊥ := by
    by_contra hn
    apply hp
    intro i
    exact namedBayesPattern_valid hn (baseZ i) (baseObs i) (baseLab i) (t i) (p i)
      (R.point i) (R.observation i) (R.label i) (inf_le_right.trans (iInf_le _ i))
      (hΔ.trans (R.baseObsFunc i)) (hΔ.trans (R.baseLabFunc i))
      (fun j => hΔ.trans (R.baseObsValue i j)) (fun j => hΔ.trans (R.baseLabValue i j))
  exact hz.trans
    (le_antisymm ((inf_le_right : Γ ⊓ (z' ∈ᴮ (∅ : bSet B)) ≤ _).trans (bSet.bot_of_mem_empty le_rfl)) bot_le).symm

end HasNamedIidPatternReadings

#print axioms HasNamedIidPatternReadings.cylinder_eq_cell
#print axioms HasNamedIidPatternReadings.missing_eq_empty
#print axioms HasNamedIidPatternReadings.invalid_eq_empty

end A4CH
