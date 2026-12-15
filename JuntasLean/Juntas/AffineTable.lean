import Juntas.Stage
import Juntas.Affine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite tables of nonnegative weights on invertible affine maps.
The index set and maps are independent of the input probabilities.
This representation is used to count the construction work, separate
from the later support compression. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Formula

structure AffineTable (I X W : Type) [AddCommGroup W] where
  map : X → W → W
  weight : I → X → ℝ
  valid : ∀ x, IsAffine (map x)
  nonneg : ∀ i x, 0 ≤ weight i x

namespace AffineTable
variable {I X Y W V E F Z : Type} [AddCommGroup W] [AddCommGroup V]

def add (T : AffineTable I X W) (U : AffineTable I Y W) : AffineTable I (X ⊕ Y) W where
  map := Sum.elim T.map U.map
  weight i := Sum.elim (T.weight i) (U.weight i)
  valid := by rintro (x|y); exact T.valid x; exact U.valid y
  nonneg := by rintro i (x|y); exact T.nonneg i x; exact U.nonneg i y

def product (T : AffineTable I X W) (U : AffineTable I Y V) : AffineTable I (X × Y) (W × V) where
  map z := Prod.map (T.map z.1) (U.map z.2)
  weight i z := T.weight i z.1 * U.weight i z.2
  valid z := (T.valid z.1).prod (U.valid z.2)
  nonneg i z := mul_nonneg (T.nonneg i z.1) (U.nonneg i z.2)

def scale (T : AffineTable I X W) (r : ℝ) (hr : 0 ≤ r) : AffineTable I X W where
  map := T.map
  weight i x := r * T.weight i x
  valid := T.valid
  nonneg i x := mul_nonneg hr (T.nonneg i x)

def post (T : AffineTable I X W) {L : W → W} (h : IsAffine L) : AffineTable I X W where
  map x := L ∘ T.map x
  weight := T.weight
  valid x := h.comp (T.valid x)
  nonneg := T.nonneg

def copies (T : AffineTable I X W) (L : Y → W → W) (h : ∀ y, IsAffine (L y)) :
    AffineTable I (X × Y) W where
  map p := L p.2 ∘ T.map p.1
  weight i z := T.weight i z.1
  valid z := (h z.2).comp (T.valid z.1)
  nonneg i z := T.nonneg i z.1

def Efficient (T : AffineTable I X W) (a : I → Z → ℝ) (q d : ℕ) :=
  ∀ x, Builds a q d (fun i => T.weight i x)

variable {a : I → Z → ℝ} {q d r : ℕ} {T : AffineTable I X W}

theorem Efficient.mono (h : T.Efficient a q d) (hq : 1 ≤ q) (hr : d ≤ r) :
    T.Efficient a q r := fun x => (h x).mono hq hr

theorem Efficient.add {U : AffineTable I Y W} (ht : T.Efficient a q d)
    (hu : U.Efficient a q d) : (T.add U).Efficient a q d := by
  rintro (x|y)
  · exact ht x
  exact hu y

theorem Efficient.product {U : AffineTable I Y V} (ht : T.Efficient a q d)
    (hu : U.Efficient a q r) (hq : 3 ≤ q) :
    (T.product U).Efficient a q (max d r+1) :=
  fun z => (ht z.1).mul (hu z.2) hq

theorem Efficient.scale (ht : T.Efficient a q d) {c : ℝ}
    (hc : 0 ≤ c) (hb : Builds a q r (fun _ => c)) (hq : 3 ≤ q) :
    (T.scale c hc).Efficient a q (max r d+1) :=
  fun x => hb.mul (ht x) hq

theorem Efficient.post (ht : T.Efficient a q d) {L : W → W} (hl : IsAffine L) :
    (T.post hl).Efficient a q d := ht

theorem Efficient.copies (ht : T.Efficient a q d) {L : Y → W → W}
    (hl : ∀ y, IsAffine (L y)) : (T.copies L hl).Efficient a q d := fun z => ht z.1

variable [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    (i : I) (μ : Law E) (v : E → W) (g : W → ℝ)

def integrate (T : AffineTable I X W) (i : I) (μ : Law E) (v : E → W) (g : W → ℝ) :=
  ∑ x, T.weight i x * μ.mean (fun e => g (T.map x (v e)))

theorem add_eval (T : AffineTable I X W) (U : AffineTable I Y W) :
    (T.add U).integrate i μ v g = T.integrate i μ v g + U.integrate i μ v g := by
  rw [integrate,Fintype.sum_sum_type]
  rfl

theorem scale_eval (T : AffineTable I X W) {c : ℝ} (hc : 0 ≤ c) :
    (T.scale c hc).integrate i μ v g = c*T.integrate i μ v g := by
  simp only [integrate,scale,mul_assoc,mul_sum]

theorem post_eval (T : AffineTable I X W) {L : W → W} (hl : IsAffine L) :
    (T.post hl).integrate i μ v g = T.integrate i μ v (g ∘ L) := rfl

theorem copies_eval (T : AffineTable I X W) (L : Y → W → W) (hl : ∀ y, IsAffine (L y)) :
    (T.copies L hl).integrate i μ v g = T.integrate i μ v (fun x => ∑ y, g (L y x)) := by
  simp only [integrate,copies,Fintype.sum_prod_type,Law.mean_sum,mul_sum,Function.comp_apply]

theorem product_eval (T : AffineTable I X W) (U : AffineTable I Y V)
    (ν : Law F) (u : F → V) (f : W × V → ℝ) :
    (T.product U).integrate i (μ.prodLaw ν) (Prod.map v u) f =
      T.integrate i μ v (fun x => U.integrate i ν u (fun y => f (x,y))) := by
  simp only [integrate,product,Fintype.sum_prod_type,Prod.map_apply,Law.mean_prodLaw,
    Law.mean_sum,Law.mean_smul,mul_sum,mul_assoc]

end AffineTable
end Juntas.Formula
