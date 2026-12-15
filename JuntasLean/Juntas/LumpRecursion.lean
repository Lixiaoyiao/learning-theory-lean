import Juntas.ErrorLaw
import Juntas.TicketLaw

/-! Dynamic programming for the translated sparse residual. A
single step reads a table on [-(2k+1)L,(2k+1)L] and the base
integer noise table. The proof equates it to the full independent
experiment without enumerating that experiment. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {L k : ℕ} (μ : Law (Small L))

def advance (x : Small L) (y : Small (halfRange L k)) : Small (halfRange L (k+1)) :=
  clipInt _ (y.val - 2*x.val)

theorem advance_val (x : Small L) (y : Small (halfRange L k)) :
    (advance x y).val = y.val - 2*x.val := by
  have he : halfRange L (k+1) = halfRange L k + 2*L := by unfold halfRange; ring
  apply clip_val
  have h := small_bound x
  have h' := small_bound y
  omega

theorem lump_zero :
    lumpTable μ 0 = μ.map (fun x => clipInt (halfRange L 0) x.val) := by
  apply Law.ext_mean
  intro g
  rw [lumpTable,Law.mean_map,Law.mean_prodLaw,Law.mean_map]
  simp only [intLump,univ_eq_empty,sum_empty,mul_zero,sub_zero,Law.mean_const]

theorem lump_succ (k : ℕ) :
    lumpTable μ (k+1) =
      (μ.prodLaw (lumpTable μ k)).map (fun p => advance p.1 p.2) := by
  apply Law.ext_mean
  intro g
  rw [lumpTable,Law.mean_map,Law.mean_prodLaw,Law.mean_iid_succ,Law.mean_map,Law.mean_prodLaw]
  apply congrArg μ.mean
  funext x
  rw [lumpTable,Law.mean_map,Law.mean_prodLaw]
  apply congrArg (μ.iid k).mean
  funext y
  apply congrArg μ.mean
  funext z
  apply congrArg g
  apply Subtype.ext
  rw [advance_val,clip_val (lump_bound _),clip_val (lump_bound _)]
  simp only [intLump,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem lump_cell (k : ℕ) (t : Small (halfRange L (k+1))) :
    (lumpTable μ (k+1)).w t = ∑ x : Small L, ∑ y : Small (halfRange L k),
      if y.val - 2*x.val = t.val then μ.w x * (lumpTable μ k).w y else 0 := by
  rw [lump_succ,Law.map_w,Law.prob,Law.mean_prodLaw,Law.mean]
  apply sum_congr rfl
  intro x _
  rw [Law.mean,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Subtype.val_inj,advance_val]
  split <;> simp

end Juntas.LWE
