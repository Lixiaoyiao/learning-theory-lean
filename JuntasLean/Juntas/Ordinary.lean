import Juntas.Reuse
import Juntas.Clip
import Juntas.SparseSecret

/-! Independent ordinary LWE rows, conditioning on the original secret,
and truncation of the initial source errors. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {q : ℕ} [NeZero q] {M I : Type} [Fintype M] [DecidableEq M]
  [Fintype I] [DecidableEq I]

def equations (M : Type) [Fintype M] [DecidableEq M]
    (s : I → ZMod q) (ν : Law (ZMod q)) :=
  Law.piLaw fun _ : M => ordinary s ν

theorem equations_law (s : I → ZMod q) (ν : Law (ZMod q)) :
    equations M s ν =
    ((Law.uniform (M → I → ZMod q)).prodLaw (iidColumns M ν)).map
      (fun z i => encodeSecret s (z.1 i,z.2 i)) := by
  unfold equations ordinary iidColumns
  rw [← Law.pi_map (fun _ : M => (Law.uniform _).prodLaw ν) (fun _ => encodeSecret s),
    Law.pi_prod,Law.uniform_pi,Law.map_comp]
  rfl

theorem equations_close (s : I → ZMod q) {μ ν : Law (ZMod q)} {ε : ℝ} (h : Close ε μ ν) :
    Close (Fintype.card M * ε) (equations M s μ) (equations M s ν) :=
  Law.pi_close (fun _ => (h.product_left _).map _)

variable {U : ℝ} (hu : 0 < U)
def boundedSource (M : Type) [Fintype M] [DecidableEq M] (s : I → ZMod q) (d : ℕ) :=
  (iidColumns M (clipped hu d)).bind (fun e =>
    (Law.uniform (M → I → ZMod q)).map (publicSource (fun i => (e i).val) s))

theorem bounded_eq (s : I → ZMod q) (d : ℕ) :
    boundedSource hu M s d = equations M s
      ((clipped hu d).map fun x => (x.val:ZMod q)) := by
  rw [equations_law]
  have he := Law.pi_map (fun _ : M => clipped hu d) (fun _ x => (x.val:ZMod q))
  apply Law.ext_mean
  intro f
  rw [boundedSource,Law.mean_bind,Law.mean_map,Law.mean_prod_comm]
  unfold iidColumns
  rw [← he,Law.mean_map]
  simp only [Law.mean_map]
  rfl

theorem source_clip (h : 1 ≤ U) (s : I → ZMod q) (d : ℕ) :
    Close (Fintype.card M * cutLoss U d) (equations M s (wrap hu q))
      (boundedSource hu M s d) := by
  rw [bounded_eq]
  exact equations_close _ (clip_test hu h d (fun n => (n:ZMod q)))

def shiftResponse (s : I → ZMod q) (z : Row I q) : Row I q := encodeSecret s z

omit [NeZero q] [DecidableEq I] in
theorem shift_add (s t : I → ZMod q) (z : Row I q) :
    shiftResponse t (encodeSecret s z) = encodeSecret (s+t) z := by
  simp only [shiftResponse,encodeSecret,dot,Pi.add_apply,add_mul,sum_add_distrib]
  congr 1
  abel

def secretShift (t : I → ZMod q) : Equiv.Perm (Row I q) where
  toFun := shiftResponse t
  invFun z := (z.1,z.2-dot t z.1)
  left_inv z := by simp [shiftResponse,encodeSecret]
  right_inv z := by simp [shiftResponse,encodeSecret]

theorem shift_equations (s t : I → ZMod q) (ν : Law (ZMod q)) :
    (equations M s ν).map (fun z => shiftResponse t ∘ z) = equations M (s+t) ν := by
  rw [equations_law,Law.map_comp,equations_law]
  apply congrArg (Law.map _)
  funext z i
  exact shift_add _ _ _

theorem shift_null (t : I → ZMod q) :
    (Law.uniform (M → Row I q)).map (fun z => shiftResponse t ∘ z) = Law.uniform _ :=
  Law.map_equiv_uniform (Equiv.piCongrRight fun _ => secretShift t)

end Juntas.LWE
