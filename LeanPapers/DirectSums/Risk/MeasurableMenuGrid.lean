import LeanPapers.DirectSums.Risk.FiniteRounding
import LeanPapers.DirectSums.Risk.PointwiseMenuSelectors

/-! Measurable finite-grid simulation of a finite predictive menu, even when
its actual labels vary in an uncountable space. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {W Y : Type*} [Fintype W]

def menuLabelMass (labels : W → Y) (p : Law W) (y : Y) : ℝ :=
  ∑ i, if labels i = y then p.mass i else 0

theorem menuLabelMass_nonneg (labels : W → Y) (p : Law W) (y : Y) :
    0 ≤ menuLabelMass labels p y := by
  unfold menuLabelMass
  exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [p.mass_nonneg])

theorem menuLabelMass_le_one (labels : W → Y) (p : Law W) (y : Y) :
    menuLabelMass labels p y ≤ 1 := by
  unfold menuLabelMass
  rw [← p.sum_mass]
  exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp [p.mass_nonneg])

private theorem exists_menu_grid [Nonempty W] (labels : W → Y) (p : Law W) (M : ℕ) :
    ∃ decode : Fin M → W, ∀ y, (M:ℝ)*menuLabelMass labels p y-1 ≤
      (Fintype.card {r : Fin M // labels (decode r) = y}:ℝ) := by
  let V := Set.range labels
  let encode (i : W) : V := ⟨labels i,mem_range_self i⟩
  have hs : Function.Surjective encode := by
    rintro ⟨y,⟨i,rfl⟩⟩
    exact ⟨i,rfl⟩
  letI : Finite V := Finite.of_surjective _ hs
  letI : Fintype V := Fintype.ofFinite _
  letI : Nonempty V := Nonempty.map encode inferInstance
  let p' := p.map encode
  obtain ⟨a,ha⟩ := exists_finiteDecoder (Ω := Fin M) p'
  let lift (v : V) := hs v |>.choose
  have hLift (v : V) : labels (lift v) = v.val := congrArg Subtype.val (hs v).choose_spec
  refine ⟨fun j => lift (a j),fun y => ?_⟩
  by_cases hy : y ∈ V
  · let v : V := ⟨y,hy⟩
    have hMass : p'.mass v = menuLabelMass labels p y := by
      unfold p' Law.map menuLabelMass
      simp [encode,v,Subtype.ext_iff]
    have hEquiv : {r : Fin M // a r = v} ≃ {r : Fin M // labels (lift (a r)) = y} := by
      apply Equiv.subtypeEquivRight
      intro r
      rw [hLift,Subtype.ext_iff]
    have h := ha v
    simp only [Fintype.card_fin,hMass] at h
    refine h.trans_eq (congrArg (fun n : ℕ => (n:ℝ)) ?_)
    exact @Fintype.card_congr _ _
      (@Subtype.fintype (Fin M) (fun r => a r = v) (fun r => Classical.propDecidable (a r = v)) (Fin.fintype M))
      (@Subtype.fintype (Fin M) (fun r => labels (lift (a r)) = y)
        (fun r => Classical.propDecidable (labels (lift (a r)) = y)) (Fin.fintype M)) hEquiv
  · have hMass : menuLabelMass labels p y = 0 := by
      unfold menuLabelMass
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun he => hy ⟨i,he⟩)
    rw [hMass,mul_zero,zero_sub]
    exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)

/-- Rounded prediction counts on a finite uniform grid, with a joint
measurable decoder when the label map and probabilities are measurable. -/
theorem exists_measurable_menu_grid {Q : Type*} [MeasurableSpace Q] [MeasurableSpace Y]
    [MeasurableEq Y] [Nonempty W] (labels : Q → W → Y) (p : Q → Law W)
    (hl : ∀ i, Measurable (fun q => labels q i)) (hp : ∀ i, Measurable (fun q => (p q).mass i)) (M : ℕ) :
    ∃ decode : Q → Fin M → Y, Measurable (fun qr : Q × Fin M => decode qr.1 qr.2) ∧
      ∀ q y, (M:ℝ)*menuLabelMass (labels q) (p q) y-1 ≤
        (Fintype.card {r : Fin M // decode q r = y}:ℝ) := by
  obtain ⟨tables,hEnum⟩ := exists_surjective_nat (Fin M → W)
  let OK (q : Q) (j : ℕ) := ∀ i : W, (M:ℝ)*menuLabelMass (labels q) (p q) (labels q i)-1 ≤
    (Fintype.card {r : Fin M // labels q (tables j r) = labels q i}:ℝ)
  have hOK (q : Q) : ∃ j, OK q j := by
    obtain ⟨d,hd⟩ := exists_menu_grid (labels q) (p q) M
    obtain ⟨i,hi⟩ := hEnum d
    exact ⟨i,fun j => by simpa only [hi] using hd (labels q j)⟩
  let pick (q : Q) := Nat.find (hOK q)
  have hPick : Measurable pick := by
    apply measurable_find
    intro j
    change MeasurableSet {q | OK q j}
    unfold OK
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le
    · have hMass : Measurable (fun q => menuLabelMass (labels q) (p q) (labels q i)) := by
        unfold menuLabelMass
        exact Finset.measurable_sum _ (fun u _ => Measurable.ite (measurableSet_eq_fun (hl u) (hl i))
          (hp u) measurable_const)
      exact (hMass.const_mul _).sub_const _
    · have hEq (q : Q) : (Fintype.card {r : Fin M // labels q (tables j r) = labels q i}:ℝ) =
          ∑ r : Fin M, if labels q (tables j r) = labels q i then (1:ℝ) else 0 := by
        rw [Fintype.card_subtype,Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro r _
        split_ifs <;> simp
      simp_rw [hEq]
      exact Finset.measurable_sum _ (fun r _ => Measurable.ite
        (measurableSet_eq_fun (hl (tables j r)) (hl i)) measurable_const measurable_const)
  let pred (q : Q) (r : Fin M) := labels q (tables (pick q) r)
  refine ⟨pred,?_,fun q y => ?_⟩
  · have h : Measurable (fun z : (ℕ × Fin M) × Q => labels z.2 (tables z.1.1 z.1.2)) :=
      measurable_from_prod_countable_right (fun jr => hl (tables jr.1 jr.2))
    exact h.comp (((hPick.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst)
  · by_cases hy : ∃ i, labels q i = y
    · obtain ⟨i,rfl⟩ := hy
      exact Nat.find_spec (hOK q) i
    · have hMass : menuLabelMass (labels q) (p q) y = 0 := by
        unfold menuLabelMass
        exact Finset.sum_eq_zero (fun i _ => if_neg (fun he => hy ⟨i,he⟩))
      rw [hMass,mul_zero,zero_sub]
      exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)

end LeanPapers.DirectSums.Risk
