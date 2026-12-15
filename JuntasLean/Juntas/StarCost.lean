import Juntas.FaceTable
import Juntas.StarEdge

/-! Cost of the three polynomial discrepancies and the signed
redistribution. The variable denominator p⁹ is part of the circuit. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)


section Constants
omit [NeZero q]
variable {I : Type} {a : I → E → ℝ}

theorem two : Builds a (width E q) 1 (fun _ => 2) := by
  simpa using (Builds.nat (a := a) (show 2 < width E q by unfold width; omega))

theorem three : Builds a (width E q) 1 (fun _ => 3) := by
  simpa using (Builds.nat (a := a) (show 3 < width E q by unfold width; omega))

theorem five : Builds a (width E q) 1 (fun _ => 5) := by
  simpa using (Builds.nat (a := a) (show 5 < width E q by unfold width; omega))

theorem six : Builds a (width E q) 1 (fun _ => 6) := by
  simpa using (Builds.nat (a := a) (show 6 < width E q by unfold width; omega))

theorem eleven : Builds a (width E q) 1 (fun _ => 11) := by
  simpa using (Builds.nat (a := a) (show 11 < width E q by unfold width; omega))

theorem unit_cost : Builds a (width E q) 1 (fun _ => 1) :=
  Builds.one (by unfold width; omega)

end Constants

def SimpleWeight (σ : Noise E B) (C q : ℕ) (w : ℝ → ℝ → ℝ) :=
  ∀ f g, Cost σ C q 19 f → Cost σ C q 19 g →
    Cost σ C q 22 (fun i => w (f i) (g i))

omit [NeZero C] [NeZero q] in
theorem simple_A : SimpleWeight σ C q weightA := by
  intro _ _ _ _
  exact (eleven.div three roomy).mono (by unfold width; omega) (by decide)

omit [NeZero C] [NeZero q] in
theorem simple_B : SimpleWeight σ C q weightB := by
  intro _ g _ hg
  exact (three.mul hg roomy).add ((hg.add unit_cost roomy).div three roomy) roomy

omit [NeZero C] [NeZero q] in
theorem simple_C : SimpleWeight σ C q weightC := by
  intro f g hf hg
  exact ((three.mul hf roomy).mul hg roomy).add ((hf.add hg roomy).div three roomy) roomy

variable {w : ℝ → ℝ → ℝ}

omit [NeZero C] [NeZero q] in
theorem outside_cost {f g h : Domain σ C → ℝ} (hf : Cost σ C q 19 f)
    (hg : Cost σ C q 19 g) (hh : Cost σ C q 19 h) :
    Cost σ C q 24 (fun i => outside (f i) (g i) (h i)) :=
  (unit_cost.sub ((((five.div six roomy).mul hf roomy).mul hg roomy).mul hh roomy) roomy).sub
    ((hg.mul hh roomy).div six roomy) roomy

theorem adjust_cost (hw : SimpleWeight σ C q w) (b c : Fin H) (a : ZMod q) :
    Cost σ C q 25 (fun i => adjustment m (realized σ m i) w b c a) := by
  let t := (halves m).symm a
  have hh := density σ m t.2
  have hb := density σ m b
  have hc := density σ m c
  have ho := outside_cost σ hh hb hc
  by_cases ht : t.1 = true
  · refine (ho.mono (by unfold width; omega) (by decide : 24 ≤ 25)).congr ?_
    intro i
    exact (if_pos ht).symm
  have h₀ := ((unit_cost.sub hh roomy).mul (hw _ _ hb hc) roomy).sub ho roomy
  refine h₀.congr ?_
  intro i
  exact (if_neg ht).symm

def multiplier (w : ℝ → ℝ → ℝ) (b c : Fin H) (a : ZMod q) (i : Domain σ C) :=
  let A := realized σ m i
  A.W b*A.W c/6 + adjustment m A w b c a / (source σ i).p^9

theorem multiplier_cost (hw : SimpleWeight σ C q w) (b c : Fin H) (a : ZMod q) :
    Cost σ C q 27 (multiplier σ m w b c a) :=
  (((centers σ m b).mul (centers σ m c) roomy).div six roomy).add
    ((adjust_cost σ m hw b c a).div ((Builds.atom σ.z).pow roomy 9) roomy) roomy

end Juntas.LWE.Template
