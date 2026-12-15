import Juntas.PathMap

/-! Coordinatewise hybrids and exact resampling of a product law.
Useful also when the distinguished coordinate is itself a pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Law
variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]

def swapCoordinate (i : J) : Equiv.Perm ((J → X) × X) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv _ := by simp
  right_inv _ := by simp

theorem coordinate (μ ν : J → Law X) (i : J) (h : ∀ j, j ≠ i → μ j = ν j)
    (g : (J → X) → ℝ) :
    (piLaw ν).mean g = (piLaw μ).mean (fun z => (ν i).mean (fun x => g (Function.update z i x))) := by
  have hh : (piLaw ν).mean g =
      ((piLaw ν).prodLaw (μ i)).mean (fun z => g z.1) := by
    rw [mean_prodLaw]
    simp
  rw [hh,mean,← Equiv.sum_comp (swapCoordinate i),Fintype.sum_prod_type]
  simp only [mean,mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  change ((∏ j, (ν j).w (Function.update z i x j)) * (μ i).w (z i)) * _ =
    (∏ j, (μ j).w (z j)) * ((ν i).w x * _)
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => (μ j).w (z j))
    (mem_univ i),Function.update_self]
  have he : ∏ j ∈ univ.erase i, (ν j).w (Function.update z i x j) =
      ∏ j ∈ univ.erase i, (μ j).w (z j) := by
    apply prod_congr rfl
    intro j hj
    have hn := (mem_erase.mp hj).1
    rw [Function.update_of_ne hn,h j hn]
  rw [he]
  change _ * g (Function.update z i x) = _
  ring

theorem resample (μ : J → Law X) (i : J) (g : (J → X) → ℝ) :
    (piLaw μ).mean g = (piLaw μ).mean (fun z => (μ i).mean (fun x => g (Function.update z i x))) :=
  coordinate μ μ i (fun _ _ => rfl) g


theorem pi_map (μ : J → Law X) (f : J → X → Y) :
    (piLaw μ).map (fun z i => f i (z i)) = piLaw (fun i => (μ i).map (f i)) := by
  unfold map
  rw [pi_bind]
  apply congrArg (bind _)
  funext z
  ext y
  simp only [point,piLaw]
  by_cases he : (fun i => f i (z i)) = y
  · subst y; simp
  rw [if_neg he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  symm
  apply prod_eq_zero (mem_univ i)
  exact if_neg hi

theorem pi_one (μ ν : J → Law X) (i : J) (h : ∀ j, j ≠ i → μ j = ν j)
    {ε : ℝ} (hh : Close ε (μ i) (ν i)) : Close ε (piLaw μ) (piLaw ν) := by
  intro g hg
  rw [coordinate μ ν i h g,resample μ i g]
  exact mean_abs_diff _ fun z => hh _ (fun x => hg _)

theorem pi_close {μ ν : J → Law X} {ε : ℝ} (h : ∀ j, Close ε (μ j) (ν j)) :
    Close (Fintype.card J * ε) (piLaw μ) (piLaw ν) := by
  let K (S : Finset J) (i : J) := if i ∈ S then ν i else μ i
  have he (S : Finset J) : Close (S.card * ε) (piLaw μ) (piLaw (K S)) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [K,notMem_empty,if_false,card_empty,Nat.cast_zero,zero_mul]
      exact Close.refl _ le_rfl
    | insert i S hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ih.trans (pi_one _ _ i (fun j hj => by simp [K,hj]) (by simpa [K,hi] using h i))
  simpa [K] using he univ

end Juntas.Law
