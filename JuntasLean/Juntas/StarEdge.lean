import Juntas.Cancellation
import Juntas.StarArithmetic
import Juntas.Mixture

/-! Constructing a single corrected edge of the high-bit star. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    {σ : Noise E B} (m : Moduli B C H q) (A : Half σ C H q)

def adjustment (m : Moduli B C H q) (A : Half σ C H q)
    (w : ℝ → ℝ → ℝ) (b c : Fin H) (a : ZMod q) :=
  let z := (halves m).symm a
  if z.1 then outside (A.P z.2) (A.P b) (A.P c)
    else inside w (A.P z.2) (A.P b) (A.P c)

theorem adjustment_low (w : ℝ → ℝ → ℝ) (b c a : Fin H) :
    adjustment m A w b c (low q a) = inside w (A.P a) (A.P b) (A.P c) := by
  have he : (halves m).symm (low q a) = (false,a) := (halves m).symm_apply_apply (false,a)
  simp [adjustment,he]

theorem adjustment_high (w : ℝ → ℝ → ℝ) (b c a : Fin H) :
    adjustment m A w b c (high q a) = outside (A.P a) (A.P b) (A.P c) := by
  have he : (halves m).symm (high q a) = (true,a) := (halves m).symm_apply_apply (true,a)
  simp [adjustment,he]

theorem adjustment_centered (w : ℝ → ℝ → ℝ) (b c : Fin H) :
    Centered C (adjustment m A w b c) := by
  apply centered_from_halves _ _ m
  intro g
  simp only [adjustment_low,adjustment_high,inside,sub_add_cancel]
  have hh := class_zero m.divH A.output_classes (fun j => w (A.P b) (A.P c) * g j)
  simpa only [mul_assoc] using hh

theorem reserve_nonneg (hp : 1/(2*C:ℝ) ≤ σ.p) {w : ℝ → ℝ → ℝ} (hw : WeightOK w)
    (b c : Fin H) (a : ZMod q) :
    0 ≤ A.W b * A.W c / 6 + adjustment m A w b c a / σ.p^9 := by
  apply corrected_nonneg _ (A.reserve b) (A.reserve c) (p_pos σ (NeZero.pos C) hp)
    (tolerance_small m hp)
  obtain ⟨hδ,hu⟩ := tolerance_range σ m hp
  unfold adjustment
  dsimp only
  split
  · exact (outside_bound hu (A.accurate _) (A.accurate _) (A.accurate _)).trans (by linarith)
  exact inside_bound hw hu (A.accurate _) (A.accurate _) (A.accurate _)

def observe9 (q : ℕ) : Nine (ZMod q) → Tri (ZMod q) := tripleMap testVal

abbrev Can9 (σ : Noise E B) (q : ℕ) :=
  Attain (nineLaw σ) (input9 σ q) (observe9 q)

def constrained (σ : Noise E B) (C : ℕ) (b : Fin H) (D : ZMod q) (e : Tri E) :=
  testVal (word C (low q b) D (embed3 σ q e))

def pairDraw (σ : Noise E B) (C : ℕ) (b c : Fin H) (D F : ZMod q)
    (g : Tri (ZMod q) → ℝ) (x : Nine E) (t : ZMod q) :=
  g (t,constrained σ C b D x.2.1,constrained σ C c F x.2.2)

omit [NeZero C] in
theorem edge_single (b c : Fin H) (D F : ZMod q) (a : ZMod q)
    (m : Moduli B C H q) :
    Can9 σ q (fun g => (nineLaw σ).mean
      (fun x => driftMean σ q (pairDraw σ C b c D F g) x a)) := by
  let L (v : Nine (ZMod q)) := shear C v a (low q b) (low q c) D F
  let P (v : Nine (ZMod q)) (g : Tri (ZMod q) → ℝ) :=
    (nineLaw σ).mean (fun e => g (observe9 q (L v (input9 σ q e))))
  have he (v) : Can9 σ q (P v) :=
    Attain.single (shear_affine _ v _ _ _ _ _ (m.odd_unit _))
  apply (Attain.uniform he).congr
  intro g
  rw [← Law.mean_uniform]
  unfold P
  rw [Law.mean_comm]
  apply congrArg (nineLaw σ).mean
  funext x
  rw [Law.mean_uniform]
  apply congrArg avg
  funext v
  simp only [observe9,tripleMap,L,shear,read_free]
  rfl

end Juntas.LWE
