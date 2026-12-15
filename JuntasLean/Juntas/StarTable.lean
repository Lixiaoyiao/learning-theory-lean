import Juntas.EdgeSum
import Juntas.Fibers

/-! One public list for the four high-bit patterns. The two cyclic
changes of coordinates act on the output maps only. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)


abbrev Arm (H q : ℕ) := Tri (Atom H q) ⊕ EdgeIndex H q
abbrev Panels (H q : ℕ) := ((Tri (Atom H q) ⊕ Arm H q) ⊕ Arm H q) ⊕ Arm H q

variable {w : ℝ → ℝ → ℝ}

def arm (hw : WeightOK w) : Maps σ C q (Arm H q) :=
  ((outer σ m).scale (5/6) (by norm_num)).add (edge σ m hw)

def central : Maps σ C q (Tri (Atom H q)) :=
  (face σ m).scale (1/2) (by norm_num)

def panels : Maps σ C q (Panels H q) :=
  (((central σ m).add (arm σ m weightA_ok)).add
    ((arm σ m weightB_ok).post rev_affine)).add ((arm σ m weightC_ok).post rot_affine)

theorem arm_cost (hw : WeightOK w) (hc : SimpleWeight σ C q w) :
    Cheap σ C q (arm σ m hw) 29 :=
  (((outer_cost σ m).scale (by norm_num : (0:ℝ)≤5/6)
    (five.div six roomy) roomy).mono (by unfold width; omega) (by decide)).add
    (edge_cost σ m hw hc)

theorem central_cost : Cheap σ C q (central σ m) 29 :=
  ((face_cost σ m).scale (by norm_num : (0:ℝ)≤1/2)
    (unit_cost.div two roomy) roomy).mono (by unfold width; omega) (by decide)

theorem panels_cost : Cheap σ C q (panels σ m) 29 :=
  (((central_cost σ m).add (arm_cost σ m _ (simple_A σ))).add
    ((arm_cost σ m _ (simple_B σ)).post rev_affine)).add
    ((arm_cost σ m _ (simple_C σ)).post rot_affine)

variable (i : Domain σ C)

theorem arm_eval (hw : WeightOK w) (g : Tri (ZMod q) → ℝ) :
    (arm σ m hw).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
      ∑ z, spokeTerm (realized σ m i) w z g := by
  rw [arm,add_eval,scale_eval,outer_eval,edge_eval]
  simp only [spokeTerm,sum_add_distrib,mul_sum]

set_option synthInstance.maxSize 1024 in
theorem panels_eval (g : Tri (ZMod q) → ℝ) :
    (panels σ m).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
      starSum H g := by
  rw [panels,add_eval,add_eval,add_eval,central,scale_eval,face_eval,arm_eval,
    post_eval,post_eval]
  have hr : (g ∘ observe9 q) ∘ rev = (g ∘ rev) ∘ observe9 q := rfl
  have hs : (g ∘ observe9 q) ∘ rot = (g ∘ rot) ∘ observe9 q := rfl
  rw [hr,hs,arm_eval,arm_eval,rotate_sum (fun z => spokeTerm (realized σ m i)
    weightB z (g ∘ rev)),reverse_sum (fun z => spokeTerm (realized σ m i) weightC z (g ∘ rot))]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,starSum]
  apply sum_congr rfl
  intro s _
  simp only [spoke_formula,Function.comp_apply]
  rw [show rev (low3 q (rot s)) = low3 q s from rfl,show rot (low3 q (rev s)) = low3 q s from rfl]
  simp only [rot,rev,LWE.density]
  let A := realized σ m i
  have he := congrArg (fun a => a * g (low3 q s))
    (central_identity (A.P s.1) (A.P s.2.1) (A.P s.2.2))
  unfold A at he
  linarith only [he]

end Juntas.LWE.Template
