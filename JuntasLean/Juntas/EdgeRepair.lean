import Juntas.Classes
import Juntas.Bernoulli
import Juntas.Condition

/-! Abstract repair of the boundary mass by a diffuse inward kernel.
The second kernel is used only when the plain-center deficit is positive. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE

variable {X : Type} [Fintype X]

def scatter (w : X → ℝ) (K : X → Law X) (t : X) := ∑ a, w a * (K a).w t

theorem scatter_mean (w : X → ℝ) (K : X → Law X) (g : X → ℝ) :
    ∑ a, w a * (K a).mean g = ∑ t, scatter w K t * g t := by
  simp only [scatter,Law.mean,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem scatter_scale {w v : X → ℝ} {K : X → Law X} {c : ℝ}
    (h : ∀ a, c * w a ≤ v a ∧ v a ≤ w a) (t : X) :
    c * scatter w K t ≤ scatter v K t ∧ scatter v K t ≤ scatter w K t := by
  simp only [scatter,mul_sum,← mul_assoc]
  exact ⟨sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a).1 ((K a).nonneg _),
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a).2 ((K a).nonneg _)⟩

def weightedChoice (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a+b) :=
  coin (b/(a+b)) (by positivity) ((div_le_one ht).mpr (by linarith))

theorem choice_rule {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a+b)
    (f : Bool → ℝ) :
    (a+b)*(weightedChoice a b ha hb ht).mean f = a*f false + b*f true := by
  rw [Law.mean,Fintype.sum_bool]
  simp only [weightedChoice,coin,if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

def deficit (u : X → ℝ) (K : X → Law X) (p : ℝ) (a : X) := (1-scatter u K a)/p
def rawWeight (u : X → ℝ) (K : X → Law X) (p : ℝ) (a : X) := u a + deficit u K p a
def branchWeight (u : X → ℝ) (K : X → Law X) (p : ℝ) (a : X) (z : Bool) :=
  let r := deficit u K p a / rawWeight u K p a
  if z then r else 1-r

theorem edge_data [DecidableEq X] (u : X → ℝ) (K D : X → Law X)
    {p R T : ℝ} (hp : 0 < p) (ht : 0 < T) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1)
    (hg : ∀ t, scatter u K t ≤ 1)
    (hm : ∀ t, (1-u t)*p ≤ 1 - scatter u K t)
    (hr : ∑ t, (1 - scatter u K t) ≤ R)
    (hd : ∀ a, scatter u K a < 1 → ∀ t,
      (if a = t then p else 0) ≤ (D a).w t ∧
        (D a).w t ≤ (if a = t then p else 0) + 1/T) :
    ∃ (w : X → ℝ) (π : X → Law Bool),
      w = rawWeight u K p ∧ (∀ a z, (π a).w z = branchWeight u K p a z) ∧
      (∀ a, 1 ≤ w a) ∧ (∑ a, (w a - 1) ≤ R/p) ∧
      (∀ a, 0 < (π a).w false → 0 < u a) ∧
      (∀ a, 0 < (π a).w true → scatter u K a < 1) ∧
      ∀ t, let P := scatter w (fun a => (π a).bind fun z => if z then D a else K a) t
           1 ≤ P ∧ P ≤ 1 + R/p/T := by
  let v (a : X) := (1-scatter u K a)/p
  have hv (a) : 0 ≤ v a := div_nonneg (sub_nonneg.mpr (hg a)) hp.le
  have hs : ∑ a, v a ≤ R/p := by
    unfold v; rw [← sum_div]; exact div_le_div_of_nonneg_right hr hp.le
  let w a := u a + v a
  have hw (a) : 1 ≤ w a := by
    have he : 1-u a ≤ v a := (le_div_iff₀ hp).mpr (hm a)
    unfold w
    linarith
  have hw' (a) : 0 < w a := zero_lt_one.trans_le (hw a)
  let π a := weightedChoice (u a) (v a) (hu a).1 (hv a) (hw' a)
  refine ⟨w,π,rfl,fun _ _ => rfl,hw,le_trans (sum_le_sum ?_) hs,?_,?_,?_⟩
  · intro a _
    unfold w; linarith [(hu a).2]
  · intro a ha
    change 0 < 1 - v a / (u a + v a) at ha
    have he := (div_lt_one (hw' a)).mp (show v a / w a < 1 by unfold w; linarith)
    unfold w at he
    linarith
  · intro a ha
    change 0 < v a / w a at ha
    have hh := (div_pos_iff_of_pos_right (hw' a)).mp ha
    exact sub_pos.mp ((div_pos_iff_of_pos_right hp).mp hh)
  intro t
  have he (a : X) :
      w a * ((π a).bind fun z => if z then D a else K a).w t =
      u a * (K a).w t + v a * (D a).w t :=
    choice_rule (hu a).1 (hv a) (hw' a) (fun z => (if z then D a else K a).w t)
  have he' : scatter w (fun a => (π a).bind fun z => if z then D a else K a) t =
      scatter u K t + scatter v D t := by
    unfold scatter
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => he a
  have hpoint (a : X) :
      (if a = t then v a*p else 0) ≤ v a*(D a).w t ∧
      v a*(D a).w t ≤ (if a = t then v a*p else 0) + v a/T := by
    rcases (hg a).eq_or_lt with hh|hh
    · simp [v,hh]
    obtain ⟨hl,hr'⟩ := hd a hh t
    rw [show (if a = t then v a*p else 0) = v a * (if a = t then p else 0) by split <;> simp]
    constructor
    · exact mul_le_mul_of_nonneg_left hl (hv a)
    · simpa only [mul_add,mul_one_div] using mul_le_mul_of_nonneg_left hr' (hv a)
  have h₁ := sum_le_sum (s := univ) fun a _ => (hpoint a).1
  have h₂ := sum_le_sum (s := univ) fun a _ => (hpoint a).2
  rw [sum_add_distrib,← sum_div] at h₂
  have hvp : v t * p = 1 - scatter u K t := div_mul_cancel₀ _ hp.ne'
  simp only [sum_ite_eq',mem_univ,if_true,hvp] at h₁ h₂
  dsimp only
  rw [he']
  change (1 - scatter u K t ≤ scatter v D t) at h₁
  change scatter v D t ≤ _ at h₂
  constructor <;> linarith [div_le_div_of_nonneg_right hs ht.le]

theorem edge_repair [DecidableEq X] (u : X → ℝ) (K D : X → Law X)
    {p R T : ℝ} (hp : 0 < p) (ht : 0 < T) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1)
    (hg : ∀ t, scatter u K t ≤ 1)
    (hm : ∀ t, (1-u t)*p ≤ 1 - scatter u K t)
    (hr : ∑ t, (1 - scatter u K t) ≤ R)
    (hd : ∀ a, scatter u K a < 1 → ∀ t,
      (if a = t then p else 0) ≤ (D a).w t ∧
        (D a).w t ≤ (if a = t then p else 0) + 1/T) :
    ∃ (w : X → ℝ) (π : X → Law Bool),
      (∀ a, 1 ≤ w a) ∧ (∑ a, (w a - 1) ≤ R/p) ∧
      (∀ a, 0 < (π a).w false → 0 < u a) ∧
      (∀ a, 0 < (π a).w true → scatter u K a < 1) ∧
      ∀ t, let P := scatter w (fun a => (π a).bind fun z => if z then D a else K a) t
           1 ≤ P ∧ P ≤ 1 + R/p/T := by
  obtain ⟨w,π,_,_,he⟩ := edge_data u K D hp ht hu hg hm hr hd
  exact ⟨w,π,he⟩

end Juntas.LWE
