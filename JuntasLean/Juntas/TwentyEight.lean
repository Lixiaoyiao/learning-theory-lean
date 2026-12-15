import Juntas.TwentyOne
import Juntas.Robust
import Juntas.Pullback

/-! Joint structural theorem under the actual distribution conditional on
nonzero rows. No independence between its two conclusions is required. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N O α κ : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
    [Fintype N] [Fintype α] [DecidableEq α] (c : Codec K) {k : ℕ}
    (w : Wire N (Fin (k/2)) κ α) (e : Arrangement (Fin k) O N)

def Structured (f : BoolFn α) (k : ℕ) :=
  HighOrder f k ∧ Immune f (11*(k+k/2)/4)

omit [Module F2 K] [Fintype K] in
theorem order_fraction {f : BoolFn α} (hf : Structured f k) (s : Cube α)
    (hs : s ≠ zeros _) (h : hat (signBit ∘ f) s ≠ 0) : juntaSize k ≤ 15*wt s := by
  have := hf.1 s hs h
  unfold juntaSize
  omega

theorem structure_28 (hk : 32 ≤ k) :
    (values c hk).prob (fun H => ¬ Structured (predicate c w (place e H) (systematic H)) k)
      ≤ 4 / (2:ℝ)^(10*k) := by
  let U := Law.uniform (Fin k → Fin (k/2) → K)
  have hl : 2*Fintype.card (Fin (k/2)) ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin,Fintype.card_fin]; omega
  have hb := heavy_probability c hl
  have hr := robust_probability c hl
  have ha := rows_positive (J := Fin k) (L := Fin (k/2)) c
  rw [Fintype.card_fin] at hb hr
  rw [Fintype.card_fin,Fintype.card_fin] at ha
  have hm : 1/2 ≤ U.prob NonzeroRows := le_trans (by linarith [tiny_empty hk]) ha
  have hi : 1/(2:ℝ)^(63*k) ≤ 1/(2:ℝ)^(10*k) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine le_trans (conditional_bound _ _ (legal_positive c hk) _) ?_
  refine le_trans (div_le_div₀ (by positivity : 0 ≤ 2/(2:ℝ)^(10*k))
    ?_ (by norm_num : (0:ℝ) < 1/2) hm) (by exact le_of_eq (by ring))
  refine le_trans (Law.prob_mono _ ?_) ((Law.prob_or _ (fun H => ¬Heavy c H)
    (fun H => ¬Robust (systematic H))).trans ((add_le_add hb (hr.trans hi)).trans
    (le_of_eq (by ring))))
  intro H hn
  by_contra! h
  apply hn
  refine ⟨by simpa only [Fintype.card_fin] using spectral_order c w H e h.1,
    padded_immune c w _ (image_immune c h.2 ?_ ?_)⟩
  · simp only [Fintype.card_sum,Fintype.card_fin]; omega
  simp only [Fintype.card_sum,Fintype.card_fin]
  exact immunity_parameters (by omega) rfl

end Juntas.Decoding
