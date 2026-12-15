import Juntas.NineCode

/-! A public table need only encode 90 residues per affine map on
nine coordinates. No enumeration of arbitrary functions is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

structure Frame (W I : Type) [AddCommGroup W] [Fintype I] where
  axis : I → W
  digits : W → I → ℕ
  sum : ∀ x, ∑ i, digits x i • axis i = x

namespace Frame
variable {W V I J : Type} [AddCommGroup W] [AddCommGroup V] [Fintype I] [Fintype J]

def prod (e : Frame W I) (f : Frame V J) : Frame (W × V) (I ⊕ J) where
  axis := Sum.elim (fun i => (e.axis i,0)) (fun j => (0,f.axis j))
  digits x := Sum.elim (e.digits x.1) (f.digits x.2)
  sum x := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,e.sum,f.sum]

def triple (e : Frame W I) := e.prod (e.prod e)

def ringWord (q : ℕ) [NeZero q] : Frame (ZMod q) Unit where
  axis _ := 1
  digits x _ := x.val
  sum x := by simp [nsmul_eq_mul]

variable (e : Frame W I)

def code (L : W → W) := (L 0,fun i => L (e.axis i) - L 0)
def evaluate (c : W × (I → W)) (x : W) :=
  (∑ i, e.digits x i • c.2 i) + c.1

theorem nsmul {L : W → W} (h : IsAffine L) (n : ℕ) (x : W) :
    IsAffine.lin L (n • x) = n • IsAffine.lin L x := by
  induction n with
  | zero => simp [IsAffine.lin]
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,← ih]
    unfold IsAffine.lin
    rw [h.2]
    abel

theorem evaluate_code {L : W → W} (h : IsAffine L) : e.evaluate (e.code L) = L := by
  funext x
  have he := h.lin_sum univ (fun i => e.digits x i • e.axis i) 0
  rw [e.sum,add_zero] at he
  simp_rw [nsmul h] at he
  exact he.symm

theorem affine_inj : Function.Injective (fun L : {L : W → W // IsAffine L} => e.code L.val) := by
  intro f g h
  apply Subtype.ext
  exact (e.evaluate_code f.property).symm.trans ((congrArg e.evaluate h).trans
    (e.evaluate_code g.property))

include e in
theorem affine_card [Fintype W] [DecidableEq W] :
    Fintype.card {L : W → W // IsAffine L} ≤
      (Fintype.card W)^(Fintype.card I+1) := by
  refine (Fintype.card_le_of_injective _ e.affine_inj).trans ?_
  rw [Fintype.card_prod,Fintype.card_fun,pow_succ']

end Frame

namespace LWE

def frame9 (q : ℕ) [NeZero q] := (Frame.ringWord q).triple.triple

theorem nine_card (q : ℕ) [NeZero q] :
    Fintype.card (Nine (ZMod q)) = q^9 := by
  simp only [Nine,Tri,Fintype.card_prod,ZMod.card]
  ring

theorem affine_count (q : ℕ) [NeZero q] :
    Fintype.card {L : Nine (ZMod q) → Nine (ZMod q) // IsAffine L} ≤ q^90 := by
  refine le_trans ((frame9 q).affine_card) ?_
  rw [nine_card,← pow_mul]
  simp [Fintype.card_sum]

end LWE
end Juntas
