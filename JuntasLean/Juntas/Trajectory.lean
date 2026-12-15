import Juntas.Chain
import Juntas.Batch

/-! Finite laws of observations from the same Markov trajectory. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

def jointStep (K : X → Law X) (μ : Law X) :=
  μ.bind fun x => (K x).map fun y => (x,y)

/-- The second endpoint evolves j unused steps before the next pair.
At j = 0 the adjacent recorded edges overlap in one endpoint. -/
def trajectory (K : X → Law X) (j : ℕ) :
    (M : ℕ) → Law X → Law (Fin M → X × X)
  | 0, _ => Law.point (fun i => Fin.elim0 i)
  | M+1, μ =>
    (jointStep K μ).bind (fun p =>
      (trajectory K j M (walk K j p.2)).map (fun z => Fin.cons p z))

theorem trajectory_mixing (K : X → Law X) (π : Law X) {j : ℕ} {ε : ℝ}
    (hm : ∀ x, Close ε (walk K j x) π) (M : ℕ) (μ : Law X) (h : Close ε μ π) :
    Close (M * ε) (trajectory K j M μ) ((jointStep K π).iid M) := by
  induction M generalizing μ with
  | zero =>
    intro g _
    rw [trajectory,Law.mean_point]
    have hh : ((jointStep K π).iid 0).mean g = g (fun i => Fin.elim0 i) := by
      refine Eq.trans ?_ (((jointStep K π).iid 0).mean_const _)
      apply congrArg (Law.mean _)
      funext x
      exact congrArg g (Subsingleton.elim _ _)
    simp [hh]
  | succ M ih =>
    intro g hg
    rw [trajectory,Law.mean_bind,Law.mean_iid_succ]
    simp only [Law.mean_map]
    let f (p : X × X) := ((jointStep K π).iid M).mean (fun z => g (Fin.cons p z))
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans (abs_sub_le _ ((jointStep K μ).mean f) _) (add_le_add ?_ ?_)
    · apply Law.mean_abs_diff
      exact fun p => ih _ (hm p.2) _ (fun z => hg (Fin.cons p z))
    · have hh : Close ε (jointStep K μ) (jointStep K π) := h.bind _
      exact hh f (fun p => Law.test_mean _ (fun z => hg (Fin.cons p z)))

theorem Close.refl (p : Law X) {ε : ℝ} (he : 0 ≤ ε) : Close ε p p :=
  fun _ _ => by simpa using he

theorem Close.bind_both {Y : Type} [Fintype Y] {μ ν : Law X}
    {K L : X → Law Y} {ε δ : ℝ} (h : Close ε μ ν)
    (hk : ∀ x, Close δ (K x) (L x)) : Close (ε+δ) (μ.bind K) (ν.bind L) :=
  (h.bind K).trans (Close.under _ hk)

theorem walk_stable {K L : X → Law X} {ε : ℝ} (h : ∀ x, Close ε (K x) (L x))
    (j : ℕ) (x : X) : Close (j*ε) (walk K j x) (walk L j x) := by
  induction j with
  | zero => rw [walk,walk]; exact Close.refl _ (by simp)
  | succ j ih =>
    rw [walk,walk,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.bind_both h

theorem trajectory_stable {K L : X → Law X} {ε : ℝ} (h : ∀ x, Close ε (K x) (L x))
    (j M : ℕ) {μ ν : Law X} {δ : ℝ} (hh : Close δ μ ν) (hd : 0 ≤ δ) :
    Close (δ + M * ((1+(j:ℝ))*ε)) (trajectory K j M μ) (trajectory L j M ν) := by
  induction M generalizing μ ν δ with
  | zero =>
    rw [trajectory,trajectory]
    exact Close.refl _ (by simpa)
  | succ M ih =>
    have he : 0 ≤ ε := by
      by_contra! he
      have hm : ∃ x, 0 < μ.w x := by
        by_contra! hx
        have := sum_nonpos (s := univ) (f := μ.w) (fun x _ => hx x)
        rw [μ.total] at this
        norm_num at this
      obtain ⟨x,_⟩ := hm
      have := h x (fun _ => 0) (fun _ => by norm_num)
      simp [he.not_ge] at this
    rw [trajectory,trajectory,show δ + (↑(M+1:ℕ) : ℝ) * ((1+(j:ℝ))*ε) =
      (δ+ε) + ((j:ℝ)*ε + M*((1+(j:ℝ))*ε)) by push_cast; ring]
    apply Close.bind_both (hh.bind_both (K := fun x => (K x).map fun y => (x,y))
      (L := fun x => (L x).map fun y => (x,y)) (fun x => (h x).map _))
    intro p
    exact (ih (walk_stable h j p.2) (by positivity)).map _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
theorem joint_noise :
    jointStep (noiseStep h₀ h₁) (Law.uniform (Cube ι)) = pairLaw ρ h₀ h₁ ι := by
  apply Law.ext_mean
  intro g
  rw [jointStep,Law.mean_bind,mean_pairLaw]
  simp only [noiseStep,Law.mean_map]
  rw [Law.mean_comm]
  simp only [Law.mean_uniform]

theorem spaced_pairs (M j : ℕ) (hρ : ρ ≤ 1/2)
    (hj : 30 * Fintype.card ι * M ≤ 2^j) :
    Close (1/30) (trajectory (noiseStep h₀ h₁) j M (Law.uniform (Cube ι)))
      ((pairLaw ρ h₀ h₁ ι).iid M) := by
  rw [← joint_noise]
  apply (trajectory_mixing _ _ (walk_mixing h₀ h₁ j) M _ (Close.refl _ (by positivity))).weaken
  have h : (30:ℝ) * Fintype.card ι * M ≤ 2^j := by exact_mod_cast hj
  calc
    _ ≤ M * ((Fintype.card ι:ℝ) * (1/2)^j) := by gcongr
    _ ≤ _ := by rw [div_pow,one_pow]; field_simp; linarith

end Juntas
