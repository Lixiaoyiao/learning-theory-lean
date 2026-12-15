import Juntas.Jitter
import Juntas.Star

/-! The four allowed blocks give the entire zero fiber. Translation by
the three public half-moduli gives the complementary fiber. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H q B : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (m : Moduli B C H q)

def maj3 (x y z : Bool) : Bool := (x && y) || (y && z) || (z && x)

theorem maj3_not (x y z : Bool) : maj3 (!x) (!y) (!z) = !(maj3 x y z) := by
  cases x <;> cases y <;> cases z <;> rfl

def flag (H : ℕ) (t : Tri (ZMod q)) :=
  maj3 (highBit H t.1) (highBit H t.2.1) (highBit H t.2.2)
def label (H : ℕ) (x : Nine (ZMod q)) := flag H (project x)
def complement (H q : ℕ) : Nine (ZMod q) := rep3 ((H : ZMod q),0,0)

include m in
omit [NeZero C] in
theorem label_complement (x : Nine (ZMod q)) :
    label H (x + complement H q) = !(label H x) := by
  have ht (a : Tri (ZMod q)) : testVal (a+((H:ZMod q),0,0)) = testVal a + H := by
    simp [testVal]; ring
  simp only [label,flag,project,tripleMap,complement,rep3,Prod.fst_add,Prod.snd_add,
    ht,highBit_shift m,maj3_not]

include m in
omit [NeZero C] in
theorem star_sum (g : Tri (ZMod q) → ℝ) : starSum H g =
    ∑ z, if flag H z then 0 else g z := by
  unfold starSum
  simp only [Fintype.sum_prod_type]
  simp_rw [sum_halves m]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp only [flag,test_low m,test_high m,maj3,low3,high1,tripleMap,rev,rot]
  simp
  ring

def fiber (H : ℕ) (b : Bool) (g : Nine (ZMod q) → ℝ) :=
  ∑ z, if label H z = b then g z else 0

include m in
theorem zero_fiber (hp : 1/(2*C:ℝ) ≤ σ.p) :
    Attain (nineLaw σ) (input9 σ q) id (fiber H false) := by
  obtain ⟨A⟩ := half_interval m hp
  have hh : Attain (nineLaw σ) (input9 σ q) project (starSum H) := star_exact m A hp
  apply (fill_attain hh).congr
  intro g
  rw [star_sum m,fiber,split_sum]
  apply sum_congr rfl
  intro z _
  simp only [label,project_fill]
  cases flag H z <;> simp

include m in
omit [NeZero C] in
theorem fiber_swap (b : Bool) (g : Nine (ZMod q) → ℝ) :
    fiber H b (g ∘ (fun x => x + complement H q)) = fiber H (!b) g := by
  apply Fintype.sum_equiv (Equiv.addRight (complement H q))
  intro z
  change (if label H z = b then g (z+complement H q) else 0) =
    (if label H (z+complement H q) = (!b) then g (z+complement H q) else 0)
  rw [label_complement m]
  simp

include m in
theorem attainable_fiber (hp : 1/(2*C:ℝ) ≤ σ.p) (b : Bool) :
    Attain (nineLaw σ) (input9 σ q) id (fiber H b) := by
  cases b
  · exact zero_fiber m hp
  apply ((zero_fiber m hp).post (o' := id) (IsAffine.translate (complement H q))
    (fun x => x + complement H q) (fun _ => rfl)).congr
  exact fiber_swap m false

theorem fiber_total (H : ℕ) (g : Nine (ZMod q) → ℝ) :
    fiber H false g + fiber H true g = ∑ z, g z := by
  unfold fiber
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases label H x <;> simp

include m in
omit [NeZero C] in
theorem fiber_size (b : Bool) : 2 * fiber H b (fun _ : Nine (ZMod q) => 1) =
    (Fintype.card (Nine (ZMod q)) : ℝ) := by
  have hh := fiber_swap m false (fun _ => 1)
  change fiber H false (fun _ : Nine (ZMod q) => 1) = fiber H true (fun _ => 1) at hh
  have ht := fiber_total H (fun _ : Nine (ZMod q) => 1)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  cases b <;> linarith


/- Lemmas 3 and 14, exact law on either fiber. The conclusion concerns
the entire output, not just the high bits. -/
include m in
theorem affine_transport (hp : 1/(2*C:ℝ) ≤ σ.p) (b : Bool) :
    ∃ ν : Law (Nine (ZMod q) → Nine (ZMod q)),
      (∀ L, 0 < ν.w L → IsAffine L) ∧
      ∀ g : Nine (ZMod q) → ℝ,
        ν.mean (fun L => (nineLaw σ).mean (fun e => g (L (input9 σ q e)))) =
        2 / Fintype.card (Nine (ZMod q)) * fiber H b g := by
  apply (Attain.scale (by positivity : (0:ℝ) ≤ 2 / Fintype.card (Nine (ZMod q)))
    (attainable_fiber m hp b)).normalized
  rw [div_mul_eq_mul_div,fiber_size m,div_self (by positivity)]

include m in
theorem transport_pointwise (hp : 1/(2*C:ℝ) ≤ σ.p) (b : Bool) :
    ∃ ν : Law (Nine (ZMod q) → Nine (ZMod q)),
      (∀ L, 0 < ν.w L → IsAffine L) ∧
      ∀ x, (ν.bind (fun L => (nineLaw σ).map (fun e => L (input9 σ q e)))).w x =
        if label H x = b then (2:ℝ) / Fintype.card (Nine (ZMod q)) else 0 := by
  obtain ⟨ν,hv,he⟩ := affine_transport m hp b
  refine ⟨ν,hv,fun x => ?_⟩
  rw [← Law.prob_point,Law.prob,Law.mean_bind]
  simp only [Law.mean_map]
  rw [he (fun y => @ite ℝ (y = x) (Classical.propDecidable _) 1 0),fiber]
  rw [sum_eq_single x]
  · by_cases h : label H x = b <;> simp [h]
  · intro y _ hn; simp [hn]
  simp

end Juntas.LWE
