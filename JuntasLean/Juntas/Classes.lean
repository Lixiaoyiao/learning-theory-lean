import Juntas.Experiments
import Mathlib.Data.ZMod.Basic

/-! Dividing a half-interval into classes modulo C. Rescaling within
each class gives the exact center marginal without selecting another
strip of interior points. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {C H : ℕ} [NeZero C]

def residue (C : ℕ) {H : ℕ} (a : Fin H) : ZMod C := a.val

def stripe (hd : C ∣ H) : ZMod C × Fin (H/C) ≃ Fin H where
  toFun p := ⟨p.1.val + C*p.2.val, by
    have h := Nat.mul_le_mul_left C p.2.isLt
    rw [Nat.mul_div_cancel' hd,Nat.mul_succ] at h
    have := p.1.val_lt
    omega⟩
  invFun x := (residue C x,⟨x.val / C,by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos C),Nat.div_mul_cancel hd]
    exact x.isLt⟩)
  left_inv p := by
    have hh := (Nat.div_mod_unique (a := p.1.val+C*p.2.val) (b := C)
      (d := p.2.val) (c := p.1.val) (NeZero.pos C)).mpr ⟨rfl,p.1.val_lt⟩
    apply Prod.ext
    · apply ZMod.val_injective C
      simp only [residue,ZMod.val_natCast]
      exact hh.2
    exact Fin.ext hh.1
  right_inv x := by
    apply Fin.ext
    simp only [residue,ZMod.val_natCast]
    exact Nat.mod_add_div x.val C

@[simp] theorem stripe_residue (hd : C ∣ H) (p : ZMod C × Fin (H/C)) :
    residue C (stripe hd p) = p.1 := congrArg Prod.fst ((stripe hd).symm_apply_apply p)

def ClassUniform (C : ℕ) [NeZero C] {H : ℕ} (w : Fin H → ℝ) : Prop :=
  ∀ g : ZMod C → ℝ, ∑ i, w i * g (residue C i) = ((H/C : ℕ):ℝ) * ∑ j, g j

theorem class_one (hd : C ∣ H) : ClassUniform C (fun _ : Fin H => 1) := by
  intro g
  rw [← (stripe hd).sum_comp,Fintype.sum_prod_type]
  simp [mul_sum]

theorem class_zero {w : Fin H → ℝ} (hd : C ∣ H) (hw : ClassUniform C w)
    (g : ZMod C → ℝ) : ∑ i, (1-w i)*g (residue C i) = 0 := by
  simp only [sub_mul,sum_sub_distrib,hw g,class_one hd g,sub_self]

def adjusted (hd : C ∣ H) (w : Fin H → ℝ) (a : Fin H) : ℝ :=
  (((H/C : ℕ):ℝ)/(∑ i : Fin (H/C), w (stripe hd (residue C a,i))))*w a

theorem rescale_data {w : Fin H → ℝ} {δ : ℝ} (hd : C ∣ H) (hh : 0 < H/C)
    (hw : ∀ a, 1 ≤ w a) (hδ : 0 ≤ δ) (he : ∑ a, (w a - 1) ≤ δ * ((H/C : ℕ):ℝ)) :
    ∃ v : Fin H → ℝ, v = adjusted hd w ∧ ClassUniform C v ∧
      ∀ a, (1-δ) * w a ≤ v a ∧ v a ≤ w a := by
  let L : ℝ := (H/C : ℕ)
  have hl : 0 < L := by unfold L; exact_mod_cast hh
  let S (j : ZMod C) := ∑ i : Fin (H/C), w (stripe hd (j,i))
  have hb (j : ZMod C) : L ≤ S j ∧ S j ≤ L + δ*L := by
    have hm : S j - L = ∑ i : Fin (H/C), (w (stripe hd (j,i)) - 1) := by
      simp [sum_sub_distrib,S,L]
    constructor
    · apply sub_nonneg.mp
      rw [hm]
      exact sum_nonneg fun _ _ => sub_nonneg.mpr (hw _)
    apply sub_le_iff_le_add'.mp
    rw [hm]
    rw [← (stripe hd).sum_comp,Fintype.sum_prod_type] at he
    exact le_trans (single_le_sum (f := fun j => ∑ i, (w (stripe hd (j,i)) - 1))
      (fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (hw _)) (mem_univ j)) he
  have hp (j) := lt_of_lt_of_le hl (hb j).1
  refine ⟨fun a => (L/S (residue C a))*w a,rfl,?_,?_⟩
  · intro g
    rw [← (stripe hd).sum_comp,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [stripe_residue,← sum_mul,← mul_sum]
    change L / S j * S j * g j = L * g j
    rw [div_mul_cancel₀ _ (hp j).ne']
  intro a
  let j := residue C a
  have ha : 0 ≤ w a := le_trans zero_le_one (hw a)
  constructor
  · apply mul_le_mul_of_nonneg_right _ ha
    apply (le_div_iff₀ (hp j)).mpr
    nlinarith [(hb j).1,(hb j).2]
  exact mul_le_of_le_one_left ha ((div_le_one (hp j)).mpr (hb j).1)

theorem rescale_classes {w : Fin H → ℝ} {δ : ℝ} (hd : C ∣ H) (hh : 0 < H/C)
    (hw : ∀ a, 1 ≤ w a) (hδ : 0 ≤ δ) (he : ∑ a, (w a - 1) ≤ δ * ((H/C : ℕ):ℝ)) :
    ∃ v : Fin H → ℝ, ClassUniform C v ∧
      ∀ a, (1-δ) * w a ≤ v a ∧ v a ≤ w a := by
  obtain ⟨v,_,hv⟩ := rescale_data hd hh hw hδ he
  exact ⟨v,hv⟩

end Juntas.LWE
