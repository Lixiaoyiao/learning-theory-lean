import Juntas.StarFace
import Juntas.EdgeOutput

/-! Proof of the four-block correction, summed on the lower-half cube. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H B q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (m : Moduli B C H q) (A : Half σ C H q)

def edgeTerm (w : ℝ → ℝ → ℝ) (s : Tri (Fin H)) (g : Tri (ZMod q) → ℝ) :=
  let x := A.P s.1
  let y := A.P s.2.1
  let z := A.P s.2.2
  (y*z/6 + inside w x y z) * g (low3 q s) +
  (y*z/6 + outside x y z) * g (high1 q s)

include m in
theorem whole_edge (hp : 1/(2*C:ℝ) ≤ σ.p) {w : ℝ → ℝ → ℝ} (hw : WeightOK w) :
    Can9 σ q (fun g => ∑ z, edgeTerm A w z g) := by
  have he := fun b c => edge_pair m A hp hw b c
  apply (Attain.sum (fun b => Attain.sum (he b))).congr
  intro g
  simp only [sum_add_distrib]
  rw [pair_channel A (fun x y => ∑ t, g (t,x,y))]
  rw [reverse_sum (fun z => edgeTerm A w z g)]
  rw [Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [sum_halves m,sum_halves m,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [edgeTerm,rev,low3,tripleMap,high1,adjustment_low,adjustment_high]
  ring

def spokeTerm (w : ℝ → ℝ → ℝ) (s : Tri (Fin H)) (g : Tri (ZMod q) → ℝ) :=
  5/6 * (density A s * g (high1 q s)) + edgeTerm A w s g

include m in
theorem spoke (hp : 1/(2*C:ℝ) ≤ σ.p) {w : ℝ → ℝ → ℝ} (hw : WeightOK w) :
    Can9 σ q (fun g => ∑ z, spokeTerm A w z g) := by
  apply ((Attain.scale (by norm_num : (0:ℝ) ≤ 5/6) (outer_face A)).add
    (whole_edge m A hp hw)).congr
  intro g
  simp only [spokeTerm,mul_sum,sum_add_distrib]

def starSum (H : ℕ) (g : Tri (ZMod q) → ℝ) :=
  ∑ z : Tri (Fin H), (g (low3 q z) + g (high1 q z) +
    g (rev (high1 q (rot z))) + g (rot (high1 q (rev z))))

theorem spoke_formula (w : ℝ → ℝ → ℝ) (s : Tri (Fin H)) (g : Tri (ZMod q) → ℝ) :
    spokeTerm A w s g =
    (A.P s.2.1*A.P s.2.2/6 + inside w (A.P s.1) (A.P s.2.1) (A.P s.2.2)) * g (low3 q s)
      + g (high1 q s) := by
  unfold spokeTerm edgeTerm outside density
  dsimp only
  ring

include m A in
theorem star_exact (hp : 1/(2*C:ℝ) ≤ σ.p) :
    Can9 σ q (starSum H) := by
  have h₀ := Attain.scale (by norm_num : (0:ℝ) ≤ 1/2) (central_face A)
  have h₁ := spoke m A hp weightA_ok
  have h₂ := can_rotate (S := spokeTerm A weightB) (spoke m A hp weightB_ok)
  have h₃ := can_reverse (S := spokeTerm A weightC) (spoke m A hp weightC_ok)
  apply (((h₀.add h₁).add h₂).add h₃).congr
  intro g
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,starSum]
  apply sum_congr rfl
  intro s _
  simp only [spoke_formula,Function.comp_apply]
  rw [show rev (low3 q (rot s)) = low3 q s from rfl,show rot (low3 q (rev s)) = low3 q s from rfl]
  simp only [rot,rev,density]
  linarith only [congrArg (fun a => a * g (low3 q s))
    (central_identity (A.P s.1) (A.P s.2.1) (A.P s.2.2))]

end Juntas.LWE
