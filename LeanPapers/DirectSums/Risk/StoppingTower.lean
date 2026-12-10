import LeanPapers.DirectSums.Risk.StoppingVariance
import LeanPapers.DirectSums.Risk.CompressionGeneralization

/-! Conditioning through a refined prefix and averaging the cross-layer conflicts. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {Ω : Type*} [Fintype Ω]

theorem eventMass_pos_iff (p : Law Ω) (E : Ω → Prop) :
    0 < p.eventMass E ↔ ∃ a, E a ∧ 0 < p.mass a := by
  rw [eventMass_eq_sum]
  rw [Finset.sum_pos_iff_of_nonneg (fun a _ => by split <;> simp only [p.mass_nonneg, le_rfl])]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : E a
    · exact ⟨a, h, by simpa only [if_pos h] using ha⟩
    · simp only [if_neg h, lt_irrefl] at ha
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, by simpa only [if_pos ha] using hp⟩

/-- Restricting to a positive-mass subevent removes the earlier conditioning. -/
theorem condition_nested (p : Law Ω) {E F : Ω → Prop} (hef : ∀ a, F a → E a)
    (hF : 0 < p.eventMass F) : (p.condition E).condition F = p.condition F := by
  have hE : 0 < p.eventMass E := hF.trans_le (p.eventMass_mono hef)
  let q := p.condition E
  have hm (a : Ω) (ha : E a) : p.eventMass E * q.mass a = p.mass a := by
    change p.eventMass E * (p.condition E).mass a = p.mass a
    rw [condition_mass_mul, if_pos ha]
  have hQ : p.eventMass E * q.eventMass F = p.eventMass F := by
    rw [eventMass_eq_sum q F, eventMass_eq_sum p F, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : F a
    · rw [if_pos h, if_pos h, hm a (hef a h)]
    · simp only [if_neg h, mul_zero]
  have hqF : 0 < q.eventMass F := by
    apply pos_of_mul_pos_right ?_ hE.le
    rwa [hQ]
  ext a
  change (q.condition F).mass a = (p.condition F).mass a
  apply (mul_right_inj' hF.ne').mp
  conv_lhs => rw [← hQ, mul_assoc, condition_mass_mul]
  rw [condition_mass_mul]
  by_cases h : F a
  · rw [if_pos h, if_pos h, hm a (hef a h)]
  · simp only [if_neg h, mul_zero]

end Law

variable {Ω I Y P Q : Type*} [Fintype Ω] [Fintype I] [Fintype Y] [Fintype P] [Fintype Q]

/-- For nested prefixes, the realized cross-layer conflict is controlled by the old
conflict after a single averaging over the original path law. -/
theorem expected_refined_crossConflict_le (p : Law Ω) (old : Ω → P) (next : Ω → Q)
    (forget : Q → P) (hpre : ∀ a, old a = forget (next a)) (hit : Ω → I → Option Y) :
    p.expect (fun a => ∑ i, crossHitConflict
      ((p.condition (fun z => old z = old a)).map (fun z => hit z i))
      ((p.condition (fun z => next z = next a)).map (fun z => hit z i)) /
        hitTotal ((p.condition (fun z => old z = old a)).map (fun z => hit z i))) ≤
      (p.map old).expect (fun u => ∑ i, Real.sqrt (conditionalHitConflict
        (p.condition (fun a => old a = u)) (fun a => hit a i))) := by
  let c (u : P) := p.condition (fun a => old a = u)
  let c' (z : Q) := p.condition (fun a => next a = z)
  let D (u : P) (z : Q) (i : I) :=
    crossHitConflict ((c u).map (fun a => hit a i)) ((c' z).map (fun a => hit a i)) /
      hitTotal ((c u).map (fun a => hit a i))
  change p.expect (fun a => ∑ i, D (old a) (next a) i) ≤ _
  conv_lhs => rw [← Law.mix_condition_map p old, Law.expect_mix]
  change (p.map old).expect (fun u => (c u).expect (fun a => ∑ i, D (old a) (next a) i)) ≤ _
  apply (p.map old).expect_mono_of_mass_pos
  intro u hu
  have hEq (a : Ω) (ha : 0 < (c u).mass a) : old a = u :=
    p.condition_event_of_mass_pos _ (by rwa [Law.eventMass_eq_sum]) a ha
  have he : (c u).expect (fun a => ∑ i, D (old a) (next a) i) ≤
      (c u).expect (fun a => ∑ i, D u (next a) i) :=
    (c u).expect_mono_of_mass_pos (fun a ha => by rw [hEq a ha])
  apply he.trans
  rw [Law.expect_sum]
  apply Finset.sum_le_sum
  intro i _
  have hnext (z : Q) (hz : 0 < ((c u).map next).mass z) :
      (c u).condition (fun a => next a = z) = c' z := by
    have hz' : 0 < (c u).eventMass (fun a => next a = z) := by rwa [Law.eventMass_eq_sum]
    obtain ⟨a,ha,hpa⟩ := ((c u).eventMass_pos_iff _).mp hz'
    have hforget : forget z = u := by rw [← ha, ← hpre, hEq _ hpa]
    have himp (a : Ω) (heq : next a = z) : old a = u := by rw [hpre, heq, hforget]
    have hFr : 0 < p.eventMass (fun a => next a = z) := by
      refine (p.eventMass_pos_iff _).mpr ⟨a, ha, ?_⟩
      have hpa' : 0 < p.eventMass (fun a => old a = u) * (c u).mass a :=
        mul_pos (by rwa [Law.eventMass_eq_sum]) hpa
      change 0 < p.eventMass (fun a => old a = u) * (p.condition (fun a => old a = u)).mass a at hpa'
      rwa [Law.condition_mass_mul, if_pos (hEq a hpa)] at hpa'
    exact p.condition_nested himp hFr
  have hmap : (c u).expect (fun a => D u (next a) i) = ((c u).map next).expect (fun z => D u z i) := by
    rw [Law.expect_map]
    rfl
  rw [hmap]
  refine (((c u).map next).expect_mono_of_mass_pos (fun z hz => ?_)).trans
    (refined_hit_conflict_le_sqrt (c u) next (fun z => hit z i))
  change D u z i ≤ _
  unfold D
  rw [hnext z hz]

end LeanPapers.DirectSums.Risk
