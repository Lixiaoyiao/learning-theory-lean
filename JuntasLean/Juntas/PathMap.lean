import Juntas.Trajectory
import Juntas.Rejection

/-! Relabeling Markov experiments and product transition kernels. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X Y : Type} [Fintype X] [Fintype Y]
  {K : X → Law X} {L : Y → Law Y} {f : X → Y}

theorem coupled_walk (h : ∀ x, L (f x) = (K x).map f) (j : ℕ) (x : X) :
    walk L j (f x) = (walk K j x).map f := by
  induction j with
  | zero =>
    apply Law.ext_mean
    intro g
    rw [walk,walk,Law.mean_map,Law.mean_point,Law.mean_point]
  | succ j ih =>
    rw [walk,walk,ih,Law.bind_map,Law.map_bind]
    simp_rw [h]

theorem coupled_joint (h : ∀ x, L (f x) = (K x).map f) (μ : Law X) :
    jointStep L (μ.map f) = (jointStep K μ).map (Prod.map f f) := by
  rw [jointStep,jointStep,Law.bind_map,Law.map_bind]
  simp_rw [h,Law.map_comp]
  rfl

theorem coupled_path (h : ∀ x, L (f x) = (K x).map f) (μ : Law X) (j M : ℕ) :
    trajectory L j M (μ.map f) =
      (trajectory K j M μ).map (fun z => Prod.map f f ∘ z) := by
  induction M generalizing μ with
  | zero =>
    apply Law.ext_mean
    intro g
    rw [trajectory,trajectory,Law.mean_map,Law.mean_point,Law.mean_point]
    exact congrArg g (Subsingleton.elim _ _)
  | succ M ih =>
    rw [trajectory,trajectory,coupled_joint h,Law.bind_map,Law.map_bind]
    apply congrArg (Law.bind _)
    funext p
    simp only [Prod.map,coupled_walk h,ih,Law.map_comp]
    apply congrArg (Law.map _)
    funext x i
    cases i using Fin.cases <;> simp [Prod.map]

theorem tries_map {a : X → ℝ} {b : Y → ℝ} (ha : Test a) (hb : Test b)
    (he : ∀ x, b (f x) = a x) (base μ : Law X) (t : ℕ) :
    tries (μ.map f) b hb (base.map f) t = (tries μ a ha base t).map f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply Law.ext_mean
    intro g
    rw [tries,Law.mean_map,tries,Law.mean_bind,Law.mean_map,Law.mean_bind]
    apply congrArg μ.mean
    funext x
    rw [Law.mean_bind,Law.mean_bind,ih]
    have hk : coin (b (f x)) (hb _).1 (hb _).2 = coin (a x) (ha x).1 (ha x).2 := by
      ext c
      simp [coin,he]
    rw [hk]
    apply congrArg (Law.mean _)
    funext c
    split
    · rw [Law.mean_point,Law.mean_point]
    rw [Law.mean_map]

def productStep (K : X → Law X) (L : Y → Law Y) (z : X × Y) : Law (X × Y) :=
  (K z.1).prodLaw (L z.2)

theorem Close.product_right {μ ν : Law X} {ε : ℝ} (h : Close ε μ ν) (p : Law Y) :
    Close ε (μ.prodLaw p) (ν.prodLaw p) := by
  intro g hg
  rw [Law.mean_prodLaw,Law.mean_prodLaw]
  exact h _ fun x => p.test_mean fun y => hg (x,y)

theorem Close.product_left {μ ν : Law X} {ε : ℝ} (h : Close ε μ ν) (p : Law Y) :
    Close ε (p.prodLaw μ) (p.prodLaw ν) := by
  intro g hg
  rw [Law.mean_prod_comm,Law.mean_prod_comm]
  exact h _ fun x => p.test_mean fun y => hg (y,x)

theorem Close.product {μ ν : Law X} {p q : Law Y} {ε δ : ℝ}
    (h : Close ε μ ν) (k : Close δ p q) :
    Close (ε+δ) (μ.prodLaw p) (ν.prodLaw q) :=
  (h.product_right p).trans (k.product_left ν)

theorem joint_stable {ε : ℝ} {K L : X → Law X} (h : ∀ x, Close ε (K x) (L x))
    (μ : Law X) : Close ε (jointStep K μ) (jointStep L μ) :=
  Close.under _ fun x => (h x).map _

end Juntas
