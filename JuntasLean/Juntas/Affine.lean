import Juntas.Padding
import Mathlib.Algebra.Group.Prod

/-! Invertible affine encoders, positive mixtures, and the exact
realization of a normalized output functional. The linearity condition
is additive. This suffices for every binary-secret column sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

abbrev Tri (A : Type) := A × A × A
abbrev Nine (A : Type) := Tri (Tri A)

def IsAffine {W : Type} [AddCommGroup W] (L : W → W) : Prop :=
  Function.Injective L ∧ ∀ a b, L (a+b) = L a + L b - L 0

namespace IsAffine
variable {W V : Type} [AddCommGroup W] [AddCommGroup V]

theorem ident : IsAffine (id : W → W) := ⟨Function.injective_id,by simp⟩

theorem translate (a : W) : IsAffine (fun x => x+a) := by
  exact ⟨fun _ _ h => add_right_cancel h, fun x y => by simp only [zero_add]; abel⟩

theorem comp {L M : W → W} (hL : IsAffine L) (hM : IsAffine M) : IsAffine (L ∘ M) := by
  refine ⟨hL.1.comp hM.1,?_⟩
  intro x y
  have h : M (x+y) + M 0 = M x + M y := by rw [hM.2,sub_add_cancel]
  have he := congrArg L h
  rw [hL.2,hL.2] at he
  exact eq_sub_iff_add_eq.mpr (sub_left_inj.mp he)

theorem prod {L : W → W} {M : V → V} (hL : IsAffine L) (hM : IsAffine M) :
    IsAffine (Prod.map L M) := by
  constructor
  · intro x y h
    exact Prod.ext (hL.1 (congrArg Prod.fst h)) (hM.1 (congrArg Prod.snd h))
  intro x y
  exact Prod.ext (hL.2 _ _) (hM.2 _ _)

theorem bij [Fintype W] {L : W → W} (hL : IsAffine L) : Function.Bijective L :=
  ⟨hL.1,Finite.surjective_of_injective hL.1⟩

def lin (L : W → W) (a : W) := L a - L 0
theorem lin_bij [Fintype W] {L : W → W} (h : IsAffine L) : Function.Bijective (lin L) := by
  have hi : Function.Injective (lin L) := fun _ _ he => h.1 (sub_left_inj.mp he)
  exact ⟨hi,Finite.surjective_of_injective hi⟩

theorem lin_sum {J : Type} {L : W → W} (h : IsAffine L) (S : Finset J) (A : J → W)
    (x : W) : L ((∑ j ∈ S, A j) + x) = (∑ j ∈ S, lin L (A j)) + L x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj,add_assoc,h.2,ih]
    unfold lin
    abel
end IsAffine

abbrev Functional (X : Type) := (X → ℝ) → ℝ

/-- Positive, finite, unnormalized mixtures of public affine maps. -/
inductive Attain {W E X : Type} [AddCommGroup W] [Fintype E]
    (μ : Law E) (embed : E → W) (observe : W → X) : Functional X → Prop where
  | single {L : W → W} (h : IsAffine L) :
      Attain μ embed observe (fun g => μ.mean (fun e => g (observe (L (embed e)))))
  | add {P Q : Functional X} (hp : Attain μ embed observe P) (hq : Attain μ embed observe Q) :
      Attain μ embed observe (fun g => P g + Q g)
  | scale {P : Functional X} {a : ℝ} (ha : 0 ≤ a) (hp : Attain μ embed observe P) :
      Attain μ embed observe (fun g => a * P g)
  | sum {I : Type} [Fintype I] {P : I → Functional X}
      (hp : ∀ i, Attain μ embed observe (P i)) :
      Attain μ embed observe (fun g => ∑ i, P i g)

namespace Attain
variable {W E X Y I : Type} [AddCommGroup W] [Fintype E] [Fintype I]
    {μ : Law E} {v : E → W} {o : W → X} {P Q : Functional X}

theorem congr (hp : Attain μ v o P) (h : ∀ g, P g = Q g) : Attain μ v o Q :=
  (funext h : P = Q) ▸ hp

theorem average (ν : Law I) {P : I → Functional X}
    (h : ∀ i, 0 < ν.w i → Attain μ v o (P i)) :
    Attain μ v o (fun g => ν.mean (fun i => P i g)) := by
  apply Attain.sum (P := fun i g => ν.w i * P i g)
  intro i
  rcases (ν.nonneg i).eq_or_lt with he|hh
  · apply (Attain.scale (μ := μ) (embed := v) (observe := o) (le_refl (0:ℝ))
      (Attain.single IsAffine.ident)).congr
    intro g
    rw [← he,zero_mul,zero_mul]
  exact Attain.scale hh.le (h i hh)

theorem realize [Fintype W] [DecidableEq W] (hp : Attain μ v o P) :
    ∃ a : (W → W) → ℝ, (∀ L, 0 ≤ a L) ∧ (∀ L, ¬ IsAffine L → a L = 0) ∧
      ∀ g, P g = ∑ L, a L * μ.mean (fun e => g (o (L (v e)))) := by
  induction hp with
  | @single L h =>
    refine ⟨fun T => if T = L then 1 else 0,fun T => by dsimp only; split <;> norm_num,
      fun T hn => if_neg (by rintro rfl; exact hn h),?_⟩
    intro g
    simp [ite_mul]
  | add _ _ ih ik =>
    obtain ⟨a,ha,hs,he⟩ := ih
    obtain ⟨b,hb,ht,hf⟩ := ik
    refine ⟨fun L => a L + b L,fun L => add_nonneg (ha L) (hb L),
      fun L hn => by dsimp only; rw [hs L hn,ht L hn,zero_add],?_⟩
    intro g
    simp only [add_mul,sum_add_distrib,he,hf]
  | @scale _ c hc _ ih =>
    obtain ⟨a,ha,hs,he⟩ := ih
    refine ⟨fun L => c * a L,fun L => mul_nonneg hc (ha L),
      fun L hn => by dsimp only; rw [hs L hn,mul_zero],?_⟩
    intro g
    simp only [mul_assoc,he,mul_sum]
  | @sum I _ P _ ih =>
    choose a ha hs he using ih
    refine ⟨fun L => ∑ i, a i L,fun L => sum_nonneg (fun i _ => ha i L),
      fun L hn => sum_eq_zero (fun i _ => hs i L hn),?_⟩
    intro g
    simp only [he,sum_mul]
    rw [sum_comm]

theorem normalized [Fintype W] [DecidableEq W] (hp : Attain μ v o P)
    (h : P (fun _ => 1) = 1) :
    ∃ ν : Law (W → W), (∀ L, 0 < ν.w L → IsAffine L) ∧
      ∀ g, ν.mean (fun L => μ.mean (fun e => g (o (L (v e))))) = P g := by
  obtain ⟨a,ha,hs,he⟩ := hp.realize
  have ht : ∑ L, a L = 1 := by
    rw [he] at h
    simpa using h
  exact ⟨⟨a,ha,ht⟩,fun L hl => by_contradiction (fun hn => hl.ne' (hs L hn)),
    fun g => (he g).symm⟩

end Attain
end Juntas
