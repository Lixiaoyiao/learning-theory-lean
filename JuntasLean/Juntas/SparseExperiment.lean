import Juntas.TradeLower
import Juntas.Regroup

/-! The actual sparse experiment: a uniform weight-k secret is drawn
once, then kept throughout one ungrouped tape of samples. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Trade
variable {N k M m b r : ℕ} {s : ℝ}

abbrev Input (N M : ℕ) := Fin M → Example (Cube (Fin N))

def uniformSparse (N k M : ℕ) [Nonempty (Weight (Fin N) k)] : Law (Input N M) :=
  (Law.uniform (Weight (Fin N) k)).bind fun S =>
    (sparseRow (noise_nonneg N) (noise_le N) S.val).iid M

def advantage (k : ℕ) [Nonempty (Weight (Fin N) k)] (D : Input N M → ℝ) :=
  (uniformSparse N k M).mean D - (Law.uniform _).mean D

def challenge (N k M : ℕ) (δ : ℝ) :=
  ∃ (hk : Nonempty (Weight (Fin N) k)) (D : Input N M → ℝ),
    Test D ∧ δ < @advantage N M k hk D

theorem ungroup_test (D : (Fin m → Fin b → Example (Cube (Fin N))) → ℝ)
    (μ : Law (Example (Cube (Fin N)))) :
    (μ.iid (m*b)).mean (fun z => D (Law.cut finProdFinEquiv z)) =
      ((μ.iid b).iid m).mean D := by
  rw [← Law.mean_map _ _ D,Law.iid_cut]
  rfl

theorem Win.ordinary (h : Win N r s M) (hn : Fits N r s) :
    challenge N (weight r s) (M*blocks r s) (5/12) := by
  letI hs : Nonempty (Weight (Fin N) (weight r s)) := weight_inhabited
    (by rw [Fintype.card_fin]; exact hn.secret_size.trans (Nat.log_le_self _ _))
  obtain ⟨D,hd,he⟩ := SparseGap.average h
  refine ⟨hs,fun z => D (Law.cut finProdFinEquiv z),fun _ => hd _,?_⟩
  change 5/12 < ((uniformSparse _ _ _).mean _ - (Law.uniform _).mean _)
  rw [uniformSparse,Law.mean_bind,← Law.mass_iid_uniform (α := Example (Cube (Fin N)))
    (M*blocks r s)]
  simp_rw [ungroup_test]
  rwa [Law.mean_bind] at he

theorem safe_advantage {X : Type} [Fintype X] {P P' Q Q' : Law X} {D : X → ℝ}
    (hd : Test D) (hp : Close (1/24) P P') (hq : Close (1/24) Q Q')
    (h : 5/12 < P.mean D - Q.mean D) :
    1/3 < P'.mean D - Q'.mean D := by
  linarith [(abs_le.mp (hp _ hd)).2,(abs_le.mp (hq _ hd)).1]

theorem Fits.preprocessing (h : Fits N r s) : 2^(blocks r s) ≤ N := by
  have hb : blocks r s ≤ precision N-1 := by have := h.noise_ok.2; omega
  have hn : 1 < N := by have := h.enough; omega
  exact ((Nat.pow_le_pow_left (by decide : 2 ≤ 16) _).trans
    (Nat.pow_le_pow_right (by decide) hb)).trans (Nat.pow_pred_clog_lt_self (by decide) hn).le

end Juntas.Trade
