import Juntas.Concentration
import Juntas.Batch

/-! Out-of-sample distinguishing tests. Predictors may read fresh
randomness for every evaluation, including in the null experiment. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas

variable {X H Ω : Type} [Fintype X] [Fintype Ω] [Fintype H]

abbrev Example (X : Type) := X × Bool

section
def loss (h : X → Ω → Bool) (p : Example X × Ω) : ℝ :=
  if h p.1.1 p.2 = p.1.2 then 0 else 1

omit [Fintype X] [Fintype Ω] in
theorem loss_range (h : X → Ω → Bool) (p : Example X × Ω) :
    |loss h p - 1/2| ≤ 1/2 := by
  unfold loss
  split <;> norm_num

def risk (μ : Law (Example X)) (ν : Law Ω) (h : X → Ω → Bool) :=
  (μ.prodLaw ν).mean (loss h)

theorem null_risk [Nonempty X] (ν : Law Ω) (h : X → Ω → Bool) :
    risk (Law.uniform _) ν h = 1/2 := by
  rw [risk,← Law.uniform_prod,Law.mean_prodLaw,Law.mean_prodLaw]
  have hh (x : X) : (Law.uniform Bool).mean
      (fun b => ν.mean (fun c => loss h ((x,b),c))) = 1/2 := by
    rw [Law.mean_comm _ _ (fun b c => loss h ((x,b),c))]
    refine Eq.trans ?_ (ν.mean_const (1/2))
    apply congrArg ν.mean
    funext c
    rw [Law.mean_uniform,avg,Fintype.sum_bool]
    cases he : h x c <;> norm_num [loss,he]
  simp_rw [hh]
  simp

variable (ν : Law Ω) (eval : H → X → Ω → Bool)
def accept (μ : Law (Example X)) (h : H) (v : ℕ) : ℝ :=
  ((μ.prodLaw ν).iid v).prob fun xs => empirical (loss (eval h)) xs < 3/8

omit [Fintype H] in
theorem accept_test (μ : Law (Example X)) (v : ℕ) :
    Test fun h => accept ν eval μ h v := by
  intro h
  exact ⟨Law.prob_nonneg _ _,Law.prob_le_one _ _⟩

omit [Fintype H] in
theorem accept_good (μ : Law (Example X)) (h : H) {δ : ℝ} {v : ℕ} (hv : 0 < v)
    (hd : 0 < δ) (hh : risk μ ν (eval h) ≤ 3/8-δ) :
    1 - exp (-(v:ℝ) * δ^2 / (2*(1/2)^2)) ≤ accept ν eval μ h v := by
  apply Law.prob_compl_le
  refine le_trans (Law.prob_mono _ ?_)
    ((μ.prodLaw ν).upper_tail (loss_range (eval h)) (by norm_num) hd hv)
  intro xs hxs
  unfold risk at hh
  linarith [le_of_not_gt hxs]

omit [Fintype H] in
theorem accept_null [Nonempty X] (h : H) {v : ℕ} (hv : 0 < v) :
    accept ν eval (Law.uniform _) h v ≤ exp (-(v:ℝ)/32) := by
  have hh := null_risk ν (eval h)
  unfold risk at hh
  rw [show -(v:ℝ)/32 = -(v:ℝ)*(1/8)^2/(2*(1/2)^2) by ring]
  refine le_trans (Law.prob_mono _ ?_) ((Law.prodLaw (Law.uniform (Example X)) ν).lower_tail
    (loss_range (eval h)) (by norm_num) (by norm_num : (0:ℝ) < 1/8) hv)
  intro xs hxs
  linarith

abbrev Learner (X H : Type) [Fintype H] (m : ℕ) := (Fin m → Example X) → Law H

variable {m : ℕ} (A : Learner X H m)
def success (μ : Law (Example X)) (a : ℝ) :=
  ((μ.iid m).bind A).prob fun h => risk μ ν (eval h) ≤ a

def validation (μ : Law (Example X)) (v : ℕ) :=
  ((μ.iid m).bind A).mean fun h => accept ν eval μ h v

theorem validation_lb (μ : Law (Example X)) {v : ℕ} {δ : ℝ} (hv : 0 < v)
    (hd : 0 < δ) :
    success ν eval A μ (3/8-δ) * (1 - exp (-(v:ℝ) * δ^2 / (2*(1/2)^2)))
      ≤ validation ν eval A μ v :=
  Law.lower_of_good _ _ (fun h => (accept_test ν eval μ v h).1)
    (fun h hh => accept_good ν eval μ h hv hd hh)

theorem validation_null [Nonempty X] {v : ℕ} (hv : 0 < v) :
    validation ν eval A (Law.uniform _) v ≤ exp (-(v:ℝ)/32) :=
  Law.mean_le _ (fun h => accept_null ν eval h hv)

theorem validation_stable {μ κ : Law (Example X)} {v : ℕ} {ε η : ℝ}
    (ht : Close ε (μ.iid m) (κ.iid m)) (hv : Close η (μ.iid v) (κ.iid v)) :
    |validation ν eval A μ v - validation ν eval A κ v| ≤ ε+η := by
  unfold validation
  refine le_trans (abs_sub_le _ (((κ.iid m).bind A).mean fun h => accept ν eval μ h v) _)
    (add_le_add (ht.bind A _ (accept_test ν eval μ v)) ?_)
  apply Law.mean_abs_diff
  intro h
  unfold accept
  rw [Law.iid_prod,Law.iid_prod]
  apply Close.event
  apply Close.map
  intro g hg
  rw [Law.mean_prodLaw,Law.mean_prodLaw]
  exact hv _ (fun x => (ν.iid v).test_mean (fun y => hg (x,y)))

end

variable (ν : Law Ω) (eval : H → X → Ω → Bool) {m v : ℕ} (A : Learner X H m)

/-- A bounded test of the actual m+v examples. Neither the law nor
the planted target is an input to this test. -/
def validator (v : ℕ) (z : Fin (m+v) → Example X) :=
  (A (z ∘ Fin.castAdd v)).mean (fun h => (ν.iid v).prob (fun c =>
    empirical (loss (eval h)) (fun i => (z (Fin.natAdd m i), c i)) < 3/8))

omit [Fintype X] in
theorem validator_test (v : ℕ) : Test (validator ν eval A v) :=
  fun _ => Law.test_mean _ fun _ => ⟨Law.prob_nonneg _ _,Law.prob_le_one _ _⟩

theorem validator_mean (v : ℕ) (μ : Law (Example X)) :
    (μ.iid (m+v)).mean (validator ν eval A v) = validation ν eval A μ v := by
  rw [Law.iid_append,Law.mean_map,Law.mean_prodLaw]
  unfold validation
  rw [Law.mean_bind]
  apply congrArg (μ.iid m).mean
  funext x
  have hh (y : Fin v → Example X) : Fin.append x y ∘ Fin.castAdd v = x := by
    funext i
    simp
  simp only [validator,hh,Fin.append_right]
  rw [Law.mean_comm]
  apply congrArg (A x).mean
  funext h
  rw [accept,Law.iid_prod,Law.prob_map,Law.prob,Law.mean_prodLaw]
  rfl

end Juntas
