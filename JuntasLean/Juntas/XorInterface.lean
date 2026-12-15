import Juntas.FiniteXor
import Juntas.AssumptionS

/-! Attach the fixed-secret test constructed in Theorem 4 to the
planted-XOR procedure. The sparse-parity assumption is not used. -/
noncomputable section
open Filter Real
open scoped Classical
namespace Juntas.XOR
open Decoding Trade

theorem precision_at (u : ℕ) : Trade.precision (population u) = 2*u := by
  rw [Trade.ceiling_exact]
  have he : Nat.clog 2 (population u) = 8*u := by
    refine le_antisymm (Nat.clog_le_of_le_pow le_rfl) ?_
    have h := Nat.log_le_clog 2 (population u)
    rwa [population,Nat.log_pow (by decide)] at h
  rw [he]; omega

theorem noise_at (u : ℕ) : Trade.noise (population u) = dyadic u := by
  rw [Trade.noise,precision_at,dyadic]

variable {u k r m : ℕ} {s : ℝ}
    (V : Setup (population u) r s)
    (A : PassiveMachine ((population u)^2) m)
    {P : PAC.Concept ((population u)^2)}

def test :=
  V.1.grouped V.2 A.ν A.eval A.train 400

theorem test_ok : Test (test V A) := fun _ => source_test _ _ _ _ _ _

theorem sparse_gap (h : Valid (rate u) (dyadic u) (weight r s))
    (hn : Fits (population u) r s) (hm : AdmissibleSamples (population u) r s m)
    (hp : PAC.disjoint ((population u)^2) r ≤ P) (ha : passiveGood A P) :
    MatchGap h (test V A) := by
  have hh (F : Family (Fin ((population u)^2))) (he : EqualBlocks F r) :
      2/3-1/100 ≤ success A.ν A.eval A.train (labeled (threshold F)) (3/8-1/8) := by
    rw [show (3:ℝ)/8-1/8=1/4 by norm_num]
    exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/100)).trans (ha _ (hp _ ⟨F,he,rfl⟩))
  intro S hs
  have hx := V.1.fixed_advantage V.2 A.ν A.eval A.train (odd r s) hn.sparse.2.1
    (hn.loss (q := 0) (M := m+400) hm (by omega) (by omega)) (δ := 1/8)
    (by decide) (by norm_num) (by norm_num) hh S hs
  unfold BinaryBook.run at hx
  rw [← Law.mass_iid_uniform (α := Example (Cube (Fin (population u)))) ((m+400)*blocks r s),
    ungroup_test,ungroup_test] at hx
  have he :
      sparseRow (noise_nonneg (population u)) (Trade.noise_le (population u)) S =
      sparseRow h.target_pos h.target_le S := by
    have : ∀ (x y : ℝ) (ax : 0 ≤ x) (bx : x ≤ 1) (ay : 0 ≤ y) (by' : y ≤ 1), x = y →
        sparseRow ax bx S = sparseRow ay by' S := by
      rintro _ _ _ _ _ _ rfl
      rfl
    exact this _ _ _ _ _ _ (noise_at u)
  rw [he] at hx
  exact hx

def ValidSize (u r : ℕ) (s : ℝ) := 6 ≤ u ∧ Fits (population u) r s
theorem ValidSize.fits (h : ValidSize u r s) : weight r s ≤ 8*u := by
  have he := h.2.secret_size
  rwa [population,Nat.log_pow (by decide)] at he

theorem ValidSize.extra (h : ValidSize u r s) :
    Nonempty (ExtraBook (appropriate h.1 h.fits) (3*u) (2*u)) :=
  extra_book _ (lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2)
    (Nat.pow_le_pow_right (by decide) (by have := h.1; omega))) rfl rfl

theorem ValidSize.nonempty (h : ValidSize u r s) :
    Nonempty (Weight (SupportIndex u) (weight r s)) :=
  weight_inhabited (by rw [Fintype.card_fin]; exact h.fits.trans (population_size u))

theorem ValidSize.count (h : ValidSize u r s) :
    NeZero ((population u).choose (weight r s)) :=
  ⟨Nat.choose_ne_zero (h.fits.trans (population_size u))⟩

theorem ValidSize.reads (h : ValidSize u r s) (m : ℕ) :
    NeZero (repeats u * ((m+400)*blocks r s)) := by
  have hu : 0 < u := by have := h.1; omega
  have hb : 0 < blocks r s := by have := odd r s; omega
  exact ⟨by unfold repeats; positivity⟩

end Juntas.XOR
