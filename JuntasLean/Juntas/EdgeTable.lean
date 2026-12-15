import Juntas.StarCost
import Juntas.Star

/-! The complete list of shears on one edge of the star, with
their weights. All inputs to these formulas are public. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)


abbrev EdgeIndex (H q : ℕ) :=
  Fin H × Fin H × ZMod q × ZMod q × ZMod q × Nine (ZMod q)

def edgeMap (C : ℕ) (z : EdgeIndex H q) :=
  shear C z.2.2.2.2.2 z.2.2.2.2.1 (low q z.1) (low q z.2.1) z.2.2.1 z.2.2.2.1

variable {w : ℝ → ℝ → ℝ}
def edge (hw : WeightOK w) : Maps σ C q (EdgeIndex H q) where
  map := edgeMap C
  weight i z :=
    let A := realized σ m i
    ((A.rule z.1).w z.2.2.1 * (A.rule z.2.1).w z.2.2.2.1 *
      multiplier σ m w z.1 z.2.1 z.2.2.2.2.1 i) *
      (Law.uniform _).w z.2.2.2.2.2
  valid _ := shear_affine _ _ _ _ _ _ _ (m.odd_unit _)
  nonneg i _ := mul_nonneg
    (mul_nonneg (mul_nonneg (Law.nonneg _ _) (Law.nonneg _ _))
      (reserve_nonneg m (realized σ m i) i.property hw _ _ _)) (Law.nonneg _ _)

omit [NeZero C] in
theorem uniform_nine (v : Nine (ZMod q)) :
    Cost σ C q 2 (fun _ => (Law.uniform _).w v) := by
  have hh : Fintype.card (Nine (ZMod q)) < width E q := by
    rw [nine_card]
    unfold width
    omega
  exact unit_cost.div (Builds.nat hh) roomy

theorem edge_cost (hw : WeightOK w) (hc : SimpleWeight σ C q w) :
    Cheap σ C q (edge σ m hw) 29 := by
  rintro ⟨x,y,D,F,a,v⟩
  exact (((rules σ m x D).mul (rules σ m y F) roomy).mul
    (multiplier_cost σ m hc x y a) roomy).mul (uniform_nine σ v) roomy

variable (i : Domain σ C)

omit [NeZero C] in
theorem shear_sample (b c : Fin H) (D F a : ZMod q) (g : Tri (ZMod q) → ℝ) :
    (Law.uniform (Nine (ZMod q))).mean (fun v =>
      (nineLaw (source σ i)).mean (fun e => g (observe9 q
        (shear C v a (low q b) (low q c) D F (input9 σ q e))))) =
    (nineLaw (source σ i)).mean (fun x =>
      driftMean (source σ i) q (pairDraw (source σ i) C b c D F g) x a) := by
  rw [Law.mean_comm]
  apply congrArg (Law.mean _)
  funext x
  rw [Law.mean_uniform]
  apply congrArg avg
  funext v
  simp only [observe9,tripleMap,shear,read_free]
  rfl

def free (w : ℝ → ℝ → ℝ) (b c : Fin H) (D F : ZMod q) (g : Tri (ZMod q) → ℝ) :=
  ∑ a, multiplier σ m w b c a i *
    (nineLaw (source σ i)).mean (fun x =>
      driftMean (source σ i) q (pairDraw (source σ i) C b c D F g) x a)

theorem expand_edge (hw : WeightOK w) (g : Tri (ZMod q) → ℝ) :
    (edge σ m hw).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
    ∑ b, ∑ c, ((realized σ m i).rule b).mean (fun D =>
      ((realized σ m i).rule c).mean (fun F => free σ m i w b c D F g)) := by
  unfold free
  simp_rw [← shear_sample σ i]
  rw [integrate,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Law.mean]
  apply sum_congr rfl
  intro D _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Law.mean,mul_sum]
  apply sum_congr rfl
  intro F _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [Law.mean,mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun v _ => by simp only [edge,edgeMap,mul_assoc,Function.comp_apply]

end Juntas.LWE.Template
