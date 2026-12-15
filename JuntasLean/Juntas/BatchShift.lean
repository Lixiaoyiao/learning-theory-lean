import Juntas.Ordinary

/-! Regrouping N+1 equations, and secret randomization in an
independently shifted batch. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {J X I : Type} [Fintype J] [DecidableEq J] [Fintype X]
  [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

def unpack (J X : Type) : (Option J → X) ≃ Rows X J where
  toFun f := (fun j => f (some j), f none)
  invFun z i := i.elim z.2 z.1
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem unpack_columns (ν : Law X) :
    (iidColumns (Option J) ν).map (unpack J X) =
    (iidColumns J ν).prodLaw ν := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map,Law.mean,Law.mean,← (unpack J X).sum_comp]
  apply sum_congr rfl
  intro z _
  change (∏ i, ν.w (z i)) * _ = ((∏ j, ν.w (z (some j))) * ν.w (z none)) * _
  rw [Fintype.prod_option,mul_comm (ν.w (z none))]

def gather (J I : Type) (q : ℕ) :
    (Option J → Row I q) ≃ (Public I J q × Response J q) where
  toFun z := (unpack J _ (fun i => (z i).1),unpack J _ (fun i => (z i).2))
  invFun p i := ((unpack J _).symm p.1 i,(unpack J _).symm p.2 i)
  left_inv z := by funext i; cases i <;> rfl
  right_inv _ := rfl

def shiftedTest (D : Public I J q → Response J q → ℝ) (z : Option J → Row I q) :=
  (Law.uniform (I → ZMod q)).mean fun t =>
    Function.uncurry D (gather J I q (shiftResponse t ∘ z))

omit [Fintype J] [DecidableEq J] in
theorem shifted_valid {D : Public I J q → Response J q → ℝ} (h : ∀ a, Test (D a)) :
    Test (shiftedTest D) := fun _ => Law.test_mean _ (fun _ => h _ _)

theorem single_batch (s : I → ZMod q) (ν : Law (ZMod q))
    (D : Public I J q → Response J q → ℝ) :
    (equations (Option J) s ν).mean (fun z => Function.uncurry D (gather J I q z)) =
      (Law.uniform _).mean fun A => (sourceNoise J ν).mean fun e => D A (signal A s + e) := by
  have hp := Law.map_equiv_uniform (unpack J (I → ZMod q))
  have he := unpack_columns (J := J) ν
  rw [equations_law,Law.mean_map,Law.mean_prodLaw]
  conv_rhs => rw [← hp, Law.mean_map]
  apply congrArg (Law.uniform _).mean
  funext A
  unfold sourceNoise
  rw [← he,Law.mean_map]
  rfl

theorem shifted_mean (s : I → ZMod q) (ν : Law (ZMod q))
    (D : Public I J q → Response J q → ℝ) :
    (equations (Option J) s ν).mean (shiftedTest D) =
    (Law.uniform _).mean fun A => (lweChallenge ν A).mean (D A) := by
  unfold shiftedTest
  rw [Law.mean_comm]
  simp only [lweChallenge,secretMatrix,Law.mean_bind,Law.mean_map]
  conv_rhs => rw [Law.mean_comm]
  conv_rhs => rw [← Law.map_equiv_uniform (Equiv.addLeft s),Law.mean_map]
  apply congrArg (Law.uniform (I → ZMod q)).mean
  funext t
  have hh := single_batch (s+t) ν D
  rw [← shift_equations s t ν,Law.mean_map] at hh
  exact hh

theorem shifted_null (D : Public I J q → Response J q → ℝ) :
    (Law.uniform _).mean (shiftedTest D) =
    (Law.uniform _).mean fun A => (randomResponse A).mean (D A) := by
  unfold shiftedTest
  rw [Law.mean_comm]
  refine Eq.trans ?_ ((Law.uniform (I → ZMod q)).mean_const _)
  apply congrArg (Law.uniform (I → ZMod q)).mean
  funext t
  have he := congrArg (fun μ => Law.mean μ (Function.uncurry D))
    (Law.map_equiv_uniform (gather J I q))
  dsimp only at he
  rw [Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw] at he
  have hh := congrArg (fun μ => Law.mean μ (fun z => Function.uncurry D (gather J I q z)))
    (shift_null (M := Option J) t)
  dsimp only at hh
  rw [Law.mean_map] at hh
  exact hh.trans he

theorem shifted_gap (s : I → ZMod q) (ν : Law (ZMod q))
    (D : Public I J q → Response J q → ℝ) :
    (equations (Option J) s ν).mean (shiftedTest D) - (Law.uniform _).mean (shiftedTest D) =
    advantage (Law.uniform _) (lweChallenge ν) randomResponse D := by
  rw [shifted_mean,shifted_null]
  rfl

end Juntas.LWE
