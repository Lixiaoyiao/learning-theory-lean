import Juntas.Affine

/-! Closure of the cone under independent products and randomized
postprocessing. A mixing index never depends on the hidden error. -/
noncomputable section
open Finset
namespace Juntas.Attain
variable {W V E F X Y : Type} [AddCommGroup W] [AddCommGroup V]
    [Fintype E] [Fintype F] {μ : Law E} {ν : Law F} {v : E → W} {u : F → V}
    {o : W → X} {t : V → Y} {P : Functional X} {Q : Functional Y}

theorem product (hp : Attain μ v o P) (hq : Attain ν u t Q) :
    Attain (μ.prodLaw ν) (Prod.map v u) (Prod.map o t)
      (fun g => P (fun x => Q (fun y => g (x,y)))) := by
  induction hp with
  | @single L h =>
    induction hq with
    | @single M hM =>
      apply (Attain.single (μ := μ.prodLaw ν) (embed := Prod.map v u)
        (observe := Prod.map o t) (h.prod hM)).congr
      intro g
      rw [Law.mean_prodLaw]
      rfl
    | add _ _ ih ik =>
      apply (ih.add ik).congr
      intro g
      simp only [Law.mean_add]
    | scale hc _ ih =>
      apply (Attain.scale hc ih).congr
      intro g
      simp only [Law.mean_smul]
    | sum _ ih =>
      apply (Attain.sum ih).congr
      intro g
      simp only [Law.mean_sum]
  | add _ _ ih ik => exact ih.add ik
  | scale ha _ ih => exact Attain.scale ha ih
  | sum _ ih => exact Attain.sum ih

theorem transfer (hp : Attain μ v o P) {o' : W → Y}
    (T : (Y → ℝ) → (X → ℝ))
    (h : ∀ L, IsAffine L → Attain μ v o'
      (fun g => μ.mean (fun e => T g (o (L (v e)))))) :
    Attain μ v o' (fun g => P (T g)) := by
  induction hp with
  | single hl => exact h _ hl
  | add _ _ ih ik => exact ih.add ik
  | scale ha _ ih => exact Attain.scale ha ih
  | sum _ ih => exact Attain.sum ih

theorem post (hp : Attain μ v o P) {L : W → W} (hL : IsAffine L)
    {o' : W → Y} (f : X → Y) (hf : ∀ x, o' (L x) = f (o x)) :
    Attain μ v o' (fun g => P (g ∘ f)) := by
  apply hp.transfer (fun g => g ∘ f)
  intro M hM
  apply (Attain.single (μ := μ) (embed := v) (observe := o') (hL.comp hM)).congr
  intro g
  simp only [Function.comp_apply,hf]

theorem uniform {I : Type} [Fintype I] [Nonempty I] {P : I → Functional X}
    (h : ∀ i, Attain μ v o (P i)) :
    Attain μ v o (fun g => avg (fun i => P i g)) := by
  apply (Attain.average (Law.uniform I) (P := P) (fun i _ => h i)).congr
  intro g
  rw [Law.mean_uniform]

theorem by_cases_bool {P : Bool → Functional X} (h : ∀ i, Attain μ v o (P i)) :
    Attain μ v o (fun g => (P false g + P true g)/2) := by
  apply (Attain.scale (by norm_num : (0:ℝ) ≤ 1/2) ((h false).add (h true))).congr
  intro g
  ring

end Juntas.Attain
