import Juntas.IndexedGaussian

/-! The executable sampler and its certified law are extensionally
equal. No access to an infinite sum, real number, or to π is needed
by takeTicket. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Numeric
open Sampling Gaussian
variable {L p q : ℕ} {V : ℚ}

theorem real_counts (V : ℚ) (p L : ℕ) (i : Small L) :
    (resulting V p L).w i = (tickets V p L i:ℝ)/(2^(p+1):ℕ) := by
  have hp (x : Small L) : (table_weights V (p+1) L).normalize.w x =
      (probabilities V (p+1) L x:ℝ) := by
    simp only [Weights.normalize,probabilities,Rat.cast_div,Rat.cast_sum]
  obtain ⟨ν,hν,_⟩ := count_approx _ hp (zeroSmall L) (by positivity : 0 < (2:ℕ)^(p+1))
  have he : resulting V p L = ν := by
    have h := lookup_law (tickets V p L) (zeroSmall L) ν hν
    rw [← Law.map_equiv_uniform (decodeBits (p+1)),Law.map_comp] at h
    exact h
  rw [he]
  exact hν i

theorem ticket_total (V : ℚ) (p L : ℕ) :
    ∑ i, indexedCounts V p L i = 2^(p+1) := by
  have he := (resulting V p L).total
  rw [← (index L).sum_comp] at he
  simp_rw [real_counts,← indexed_count_eq] at he
  rw [← sum_div,div_eq_iff (by positivity),one_mul] at he
  exact_mod_cast he

theorem ticket_mean (V : ℚ) (p L : ℕ) (g : ℤ → ℝ) :
    (Law.uniform (Fin (2^(p+1)))).mean (fun i => g (takeTicket V p L i)) =
      (resulting V p L).mean (fun x => g x.val) := by
  let f := fun i => g (integerAt L i)
  have hh := lookup_weight (indexedCounts V p L) (center L) (List.finRange (2*L+1)) f
  rw [← Fin.sum_univ_def,← Fin.sum_univ_def,ticket_total] at hh
  rw [← Fin.sum_univ_eq_sum_range] at hh
  rw [Law.mean_uniform,avg,Fintype.card_fin,Law.mean,← (index L).sum_comp]
  refine Eq.trans (congrArg (fun z : ℝ => z/(2^(p+1):ℕ)) hh) ?_
  dsimp only
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [real_counts,← indexed_count_eq,div_mul_eq_mul_div]
  rfl

theorem ticket_law (V : ℚ) (p L q : ℕ) [NeZero q] :
    (Law.uniform (Fin (2^(p+1)))).map (fun i => (takeTicket V p L i : ZMod q)) =
      (resulting V p L).map (fun x => (x.val : ZMod q)) := by
  apply Law.ext_mean
  intro f
  rw [Law.mean_map,Law.mean_map]
  exact ticket_mean V p L (fun n => f (n:ZMod q))

theorem ticket_gaussian (hv : 1 ≤ V) (p L q : ℕ) [NeZero q] (hp : 0 < (V:ℝ)) :
    Close (cutLoss (V:ℝ) L + (2*L+1:ℕ)/(2:ℝ)^p)
      (wrap hp q) ((Law.uniform (Fin (2^(p+1)))).map
        (fun i => (takeTicket V p L i : ZMod q))) := by
  rw [ticket_law]
  exact computed_gaussian hv _ _ _ hp

end Juntas.Numeric
