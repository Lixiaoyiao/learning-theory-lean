import Juntas.Short
import Juntas.Concentration
import Juntas.Experiments

/-! Finite-sample recovery of all short blocks, including minimality. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family ι} {K r m : ℕ}

def probes (ι : Type) [Fintype ι] (K : ℕ) : Family ι :=
  univ.filter fun S => S.Nonempty ∧ S.card ≤ K

omit [DecidableEq ι] in
@[simp] theorem mem_probes {S : Finset ι} :
    S ∈ probes ι K ↔ S.Nonempty ∧ S.card ≤ K := by simp [probes]

def probeHits (r K : ℕ) (xs : Fin m → Cube ι) (y : Fin m → Bool) :=
  (probes ι K).filter (fun S => shortGap r / 2 <
    (∑ j, signBit (y j) * signBit (vote S (xs j))) / (m:ℝ))

def findShort (r K : ℕ) (xs : Fin m → Cube ι) (y : Fin m → Bool) :=
  minimalHits (probeHits r K xs y)

theorem findShort_correct (h : Valid F) (ho : F.card % 2 = 1)
    (hr : (positions F).card ≤ r) (xs : Fin m → Cube ι)
    (ha : ∀ S ∈ probes ι K,
      |empirical (score (threshold F) S) xs - avg (score (threshold F) S)| ≤ shortGap r / 3) :
    findShort r K xs (threshold F ∘ xs) = shortBlocks F K := by
  have hb := h.count.trans hr
  have hp := shortGap_pos (show 0 < r by omega)
  let H := probeHits r K xs (threshold F ∘ xs)
  have he (S : Finset ι) : S ∈ H ↔ S ∈ probes ι K ∧ shortGap r/2 <
      empirical (score (threshold F) S) xs := mem_filter
  have hc : shortBlocks F K ⊆ H := by
    intro B hB
    obtain ⟨hB,hk⟩ := mem_filter.mp hB
    have hs : B ∈ probes ι K := mem_probes.mpr ⟨h.1 B hB,hk⟩
    refine (he _).mpr ⟨hs,?_⟩
    have hl := (abs_le.mp (ha B hs)).1
    rw [coeff_block h hB (show F.card = 2*(F.card/2)+1 by omega)] at hl
    linarith [fairCount_tie (show 2*(F.card/2)+1 ≤ r by omega)]
  apply minimalHits_eq h _ hc
  intro S hh
  obtain ⟨hs,hh⟩ := (he _).mp hh
  obtain ⟨hn,hk⟩ := mem_probes.mp hs
  have hz : avg (score (threshold F) S) ≠ 0 := by
    have hi := (abs_le.mp (ha S hs)).2
    linarith
  obtain ⟨B,hB,hsb⟩ := coeff_contains h hn hz
  exact ⟨B,mem_filter.mpr ⟨hB,(card_le_card hsb).trans hk⟩,hsb⟩

theorem probe_budget {L : ℕ} (hl : 0 < L) (hr : 0 < r)
    (hm : 36 * r * log (12*L) ≤ (m:ℝ)) :
    L * (2 * exp (-(m:ℝ) * (shortGap r / 3)^2 / (2*1^2))) ≤ 1/6 := by
  have he : -(m:ℝ) * (shortGap r / 3)^2 / (2*1^2) = -((m:ℝ)/(36*r)) := by
    rw [div_pow,shortGap,Real.sq_sqrt (by positivity)]
    ring
  rw [he,exp_neg]
  have ht : 12 * (L:ℝ) ≤ exp (m/(36*r)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp := exp_pos ((m:ℝ)/(36*r))
  field_simp
  linarith

theorem findShort_error (h : Valid F) (ho : F.card % 2 = 1)
    (hr : (positions F).card ≤ r) (hm : 0 < m)
    (hb : 36 * r * log (12*(probes ι K).card) ≤ (m:ℝ)) :
    mass (fun xs : Fin m → Cube ι =>
      findShort r K xs (threshold F ∘ xs) ≠ shortBlocks F K) ≤ 1/6 := by
  let μ := Law.uniform (Cube ι)
  have ht (S : ↥(probes ι K)) (x : Cube ι) :
      |score (threshold F) S.val x - 0| ≤ 1 := by simp [score,abs_mul]
  have hh := h.count.trans hr
  have hr' : 0 < r := by omega
  have hp := shortGap_pos hr'
  rw [← Law.prob_uniform,← Law.mass_iid_uniform]
  refine le_trans (Law.prob_mono _ ?_) ((μ.simultaneous ht (by norm_num)
    (by positivity : 0 < shortGap r / 3) hm).trans ?_)
  · intro xs hn
    by_contra! he
    apply hn
    apply findShort_correct h ho hr
    intro S hs
    simpa [μ,Law.mean_uniform] using (he ⟨S,hs⟩).le
  rw [Fintype.card_coe]
  by_cases hz : (probes ι K).card = 0
  · norm_num [hz]
  exact probe_budget (Nat.pos_of_ne_zero hz) hr' hb

end Juntas
