import Juntas.Coordinate

/-! Cutting one independent tape into disjoint batches. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Law
variable {A B C X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def cut (e : A × B ≃ C) : (C → X) ≃ (A → B → X) where
  toFun z a b := z (e (a,b))
  invFun z i := z (e.symm i).1 (e.symm i).2
  left_inv z := by funext i; simp
  right_inv z := by funext i j; simp

theorem pi_cut (μ : Law X) (e : A × B ≃ C) :
    (piLaw (fun _ : C => μ)).map (cut e) =
      piLaw (fun _ : A => piLaw fun _ : B => μ) := by
  apply ext_mean
  intro g
  rw [mean_map]
  conv_rhs => rw [mean,← (cut (X := X) e).sum_comp]
  rw [mean]
  apply sum_congr rfl
  intro z _
  change (∏ i, μ.w (z i)) * _ =
    (∏ i, ∏ j, μ.w (z (e (i,j)))) * _
  rw [← e.prod_comp (fun i => μ.w (z i)),Fintype.prod_prod_type]

theorem iid_cut {t M : ℕ} (μ : Law X) (e : Fin t × B ≃ Fin M) :
    (μ.iid M).map (cut e) = (piLaw fun _ : B => μ).iid t := pi_cut μ e

theorem cut_uniform [Nonempty X] (e : A × B ≃ C) :
    (uniform (C → X)).map (cut e) = uniform _ := map_equiv_uniform _

end Juntas.Law
