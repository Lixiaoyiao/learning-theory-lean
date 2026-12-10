import LeanPapers.DirectSums.Risk.MeasurableMenuGrid

/-! Identical labels from different stages share a single positive-weight slot. -/

open MeasureTheory Set
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Q A Y : Type*} [Fintype A]

private def chooseMenuRepresentative (default : A) (matching : A → Bool) : A :=
  if matching default = true then default
  else if h : ∃ a, matching a = true then Classical.choose h else default

private theorem chooseMenuRepresentative_matches (default : A) {matching : A → Bool}
    (h : ∃ a, matching a = true) : matching (chooseMenuRepresentative default matching) = true := by
  unfold chooseMenuRepresentative
  by_cases hd : matching default = true
  · rwa [if_pos hd]
  · rw [if_neg hd,dif_pos h]
    exact Classical.choose_spec h

private def coalescedSlot (default : A) (labels : A → Y) (a : A) : A :=
  chooseMenuRepresentative default (fun b => decide (labels b = labels a))

private theorem coalescedSlot_label (default : A) (labels : A → Y) (a : A) :
    labels (coalescedSlot default labels a) = labels a := by
  let matching (b : A) := decide (labels b = labels a)
  have h := chooseMenuRepresentative_matches default (matching := matching) ⟨a,by simp [matching]⟩
  exact of_decide_eq_true h

/-- Move each slot's mass to the representative of its label, giving the
default index priority for its label. -/
def coalescedMenuLaw (default : A) (labels : A → Y) (p : Law A) : Law A :=
  p.map (coalescedSlot default labels)

theorem coalescedMenuLaw_labelMass (default : A) (labels : A → Y) (p : Law A) (y : Y) :
    menuLabelMass labels (coalescedMenuLaw default labels p) y = menuLabelMass labels p y := by
  have he (q : Law A) : menuLabelMass labels q y = q.expect (fun a => if labels a = y then 1 else 0) := by
    unfold menuLabelMass Law.expect
    exact Finset.sum_congr rfl (fun a _ => by by_cases h : labels a = y <;> simp [h])
  rw [he,he,coalescedMenuLaw,Law.expect_map]
  exact congrArg p.expect (funext (fun a => by simp [coalescedSlot_label]))

theorem coalescedMenuLaw_default (default : A) (labels : A → Y) (p : Law A) :
    p.mass default ≤ (coalescedMenuLaw default labels p).mass default := by
  have hd : coalescedSlot default labels default = default := by
    simp [coalescedSlot,chooseMenuRepresentative]
  unfold coalescedMenuLaw Law.map
  have h := Finset.single_le_sum (s := Finset.univ) (a := default)
    (f := fun a => if coalescedSlot default labels a = default then p.mass a else 0)
    (fun a _ => by by_cases h : coalescedSlot default labels a = default <;> simp [h,p.mass_nonneg])
    (Finset.mem_univ default)
  simpa only [hd,if_true] using h

theorem coalescedMenuLaw_injOn (default : A) (labels : A → Y) (p : Law A) :
    Set.InjOn labels {a | 0 < (coalescedMenuLaw default labels p).mass a} := by
  have hs {a : A} (ha : 0 < (coalescedMenuLaw default labels p).mass a) : ∃ b, coalescedSlot default labels b = a := by
    by_contra hn
    have hz : (coalescedMenuLaw default labels p).mass a = 0 := by
      unfold coalescedMenuLaw Law.map
      exact Finset.sum_eq_zero (fun b _ => if_neg (fun h => hn ⟨b,h⟩))
    exact (ne_of_gt ha) hz
  intro a ha b hb he
  obtain ⟨i,rfl⟩ := hs ha
  obtain ⟨j,rfl⟩ := hs hb
  have hij := (coalescedSlot_label default labels i).symm.trans
    (he.trans (coalescedSlot_label default labels j))
  exact congrArg (chooseMenuRepresentative default) (funext fun c => by rw [hij])

/-- Coalescing is jointly measurable in all menu-label and weight data. -/
theorem measurable_coalescedMenuLaw_mass [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    (default : A) (labels : Q → A → Y) (p : Q → Law A)
    (hl : ∀ a, Measurable (fun q => labels q a)) (hp : ∀ a, Measurable (fun q => (p q).mass a)) (a : A) :
    Measurable (fun q => (coalescedMenuLaw default (labels q) (p q)).mass a) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hs (i : A) : Measurable (fun q => coalescedSlot default (labels q) i) := by
    apply (measurable_of_finite (chooseMenuRepresentative default)).comp
    apply measurable_pi_iff.mpr
    intro j
    exact Measurable.ite (measurableSet_eq_fun (hl j) (hl i)) measurable_const measurable_const
  unfold coalescedMenuLaw Law.map
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite
    (measurableSet_eq_fun (hs i) measurable_const) (hp i) measurable_const)

end LeanPapers.DirectSums.Risk
