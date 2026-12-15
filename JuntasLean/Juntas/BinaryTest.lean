import Juntas.BinaryBook
import Juntas.Regroup

/-! A bounded-coin distinguisher of ordinary sparse-parity rows,
with all losses expressed in terms of the actual tape length. -/
noncomputable section
open Finset
namespace Juntas.BinaryBook
variable {J α κ H Ω : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype H] [Fintype Ω] {η : ℝ}
  {h₀ : 0 ≤ η} {h₁ : η ≤ 1} {b k r m v d : ℕ}
  (W : BinaryBook (Fin b) J h₀ h₁ d)
  (e : Layout (Fin b) J κ α) (ν : Law Ω)
  (eval : H → Cube α → Ω → Bool) (A : Learner (Cube α) H m)

def exactKernel (x : BinaryInput (Fin b) J) :=
  (encodeRow W.L W.π x).bind (padExample e.pack)

def kernel (j : ℕ) (x : BinaryInput (Fin b) J) :=
  (encodeRow W.L (W.prior.output j) x).bind (padExample e.pack)

def precision (M : ℕ) := M+6

theorem rounding (M : ℕ) : (M:ℝ)*(1/2^precision M) ≤ 1/24 := by
  rw [precision,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,pow_add]
  have h : (M:ℝ) ≤ 2^M := by exact_mod_cast Nat.lt_two_pow_self.le
  linarith [Nat.cast_nonneg (α:=ℝ) M]

theorem kernel_close (M : ℕ) (μ : Law (BinaryInput (Fin b) J)) :
    Close (1/24) ((μ.bind (W.exactKernel e)).iid M)
      ((μ.bind (W.kernel e (precision M))).iid M) := by
  refine Close.weaken (Close.iid ?_ M) (rounding M)
  apply Close.under
  intro x
  exact ((W.prior.accurate _).symm.map _).bind _

def grouped (v : ℕ) (z : Fin (m+v) → Fin b → Example (Cube J)) :=
  sourceTest ν eval A (W.kernel e (precision (m+v))) v (regroup (Fin b) J ∘ z)

def run (v : ℕ) (z : Fin ((m+v)*b) → Example (Cube J)) :=
  W.grouped e ν eval A v (Law.cut finProdFinEquiv z)

theorem valid (v : ℕ) : Test (W.run e ν eval A v) :=
  fun _ => source_test _ _ _ _ _ _

theorem run_mean (v : ℕ) (μ : Law (Example (Cube J))) :
    (μ.iid ((m+v)*b)).mean (W.run e ν eval A v) =
      ((((μ.iid b).map (regroup (Fin b) J)).bind (W.kernel e (precision (m+v)))).iid (m+v)).mean
        (validator ν eval A v) := by
  unfold run
  rw [← Law.mean_map _ _ (W.grouped e ν eval A v),Law.iid_cut]
  unfold grouped
  refine (grouped_mean b (m+v) μ (sourceTest ν eval A (W.kernel e (precision (m+v))) v)).trans ?_
  rw [source_mean,validator_mean]

theorem fixed_advantage (hb : b % 2 = 1) (hbk : b*(k+1) ≤ r)
    (hl : (m+v : ℕ)*binaryLoss b η ≤ (1:ℝ)/12)
    {δ : ℝ} (hv : 400 ≤ v) (hd' : 0 < δ) (hvδ : 6 ≤ (v:ℝ)*δ^2)
    (hs : ∀ F : Family α, EqualBlocks F r →
      2/3-1/100 ≤ success ν eval A (labeled (threshold F)) (3/8-δ))
    (S : Finset J) (hS : S.card = k) :
    1/3 < ((sparseRow h₀ h₁ S).iid ((m+v)*b)).mean (W.run e ν eval A v) -
      (Law.uniform _).mean (W.run e ν eval A v) := by
  let P := plantedRows S (errors (Fin b) η h₀ h₁)
  let N := Law.uniform (BinaryInput (Fin b) J)
  have hx := pad_simulator (ε := fun t => t * binaryLoss (Fintype.card (Fin b)) η)
      (encodeRow W.L W.π) e.pack W.null (e.target S) P (fun t => (W.plant S).iid t)
  have ht := transfer_gap ν eval A hv hd' hvδ (W.exactKernel e) P N
    (labeled (threshold (e.family S))) hx.1 (hx.2 _) (hs _ (layout_equal e hb hbk S hS))
  rw [source_mean,source_mean,← validator_mean,← validator_mean,Fintype.card_fin] at ht
  rw [← Law.mass_iid_uniform (α := Example (Cube J)) ((m+v)*b),run_mean,run_mean,
    group_sparse,group_null]
  have hp := W.kernel_close e (m+v) P _ (validator_test ν eval A v)
  have hq := W.kernel_close e (m+v) N _ (validator_test ν eval A v)
  linarith only [ht,hl,(abs_le.mp hp).2,(abs_le.mp hq).1]

end Juntas.BinaryBook
