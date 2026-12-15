import Juntas.DecodeLinear
import Juntas.Available

/-! Uniform pullbacks of binary linear functionals through a random
field-valued row. No independence across different functionals is used. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding

abbrev Dual2 (K : Type) [AddCommGroup K] [Module F2 K] := K →ₗ[F2] F2

theorem digit_zero : digit2 0 = false := by decide
theorem digit_one : digit2 1 = true := by decide

theorem digit_symm_zero : digit2.symm false = 0 := digit2.symm_apply_eq.mpr digit_zero.symm

theorem digit_xor (x y : Bool) : digit2.symm (x ^^ y) = digit2.symm x + digit2.symm y := by
  apply digit2.injective
  rw [digit_add]
  simp

variable {K J L : Type} [Field K] [Module F2 K]
    (c : Codec K) (l : Dual2 (L → K))

def dualWord (v : Dual2 K) : Word :=
  fun t => digit2 (v (c.bits.symm (unitBit t)))

theorem dual_injective : Function.Injective (dualWord c) := by
  intro a b hab
  let f := fun x : Word => digit2 ((a-b) (c.bits.symm x))
  have hz (i : Bits) : (a-b) (c.bits.symm (unitBit i)) = 0 :=
    sub_eq_zero.mpr (digit2.injective (congrFun hab i))
  have he (i x) : f (flipBit i x) = f x := by
    unfold f flipBit
    rw [c.decode_add,map_add,hz,add_zero]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro x
  have h := constant_of_flips he (c.bits x) (zeros _)
  unfold f at h
  rw [Equiv.symm_apply_apply,c.decode_zero,map_zero] at h
  exact digit2.injective h

theorem word_dual_zero : dualWord c 0 = zeros Bits := by
  funext i; exact digit_zero

def pullWord (v : L → K) : Dual2 K where
  toFun x := l (x • v)
  map_add' x y := by rw [add_smul,map_add]
  map_smul' a x := by
    rcases f2_cases a with rfl|rfl <;> simp

theorem pull_add (v w : L → K) : pullWord l (v+w) = pullWord l v + pullWord l w := by
  ext x
  simp [pullWord,smul_add]

variable [Fintype K]
theorem all_words : Function.Surjective (dualWord c) := by
  have he : Fintype.card (Dual2 K) = Fintype.card Word :=
    (card_dual (V := K) (F := F2)).trans (Fintype.card_congr c.bits)
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨dual_injective c,he⟩).2

theorem all_pulls (hl : l ≠ 0) : Function.Surjective (pullWord l) := by
  have hn : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨v,hv⟩ := hn
  let p (a : K) := pullWord l (a • v)
  have hi : Function.Injective p := by
    intro a b h
    by_contra hne
    let t := (a-b)⁻¹
    have he : l (t • a • v) = l (t • b • v) := DFunLike.congr_fun h t
    have hz : l (t • (a-b) • v) = 0 := by
      rw [sub_smul,smul_sub,map_sub,he,sub_self]
    rw [← mul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] at hz
    exact hv hz
  have hs : Function.Surjective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,(card_dual (V := K) (F := F2)).symm⟩ |>.2
  intro f
  obtain ⟨a,ha⟩ := hs f
  exact ⟨a • v,ha⟩

variable [Fintype L] [DecidableEq L]
theorem uniform_pulls (hl : l ≠ 0) :
    (Law.uniform _).map (fun v => dualWord c (pullWord l v)) = Law.uniform _ := by
  have hh : (Law.uniform _).map (pullWord l) = Law.uniform _ := by
    apply uniform_of_action
    intro f
    obtain ⟨v,rfl⟩ := all_pulls l hl f
    exact ⟨Equiv.addRight v,fun y => pull_add l y v⟩
  let e := Equiv.ofBijective (dualWord c) ⟨dual_injective c,all_words c⟩
  have he := Law.map_equiv_uniform e
  rw [← hh,Law.map_comp] at he
  exact he

variable [Fintype J] [DecidableEq J]
def pullArray (H : J → L → K) (p : J × Bits) :=
  dualWord c (pullWord l (H p.1)) p.2

def concatenate (J : Type) : (J → Word) ≃ Cube (J × Bits) :=
  ⟨fun z p => z p.1 p.2,fun z i t => z (i,t),fun _ => rfl,fun _ => rfl⟩

theorem uniform_array (hl : l ≠ 0) :
    (Law.uniform (J → L → K)).map (pullArray c l) = Law.uniform _ := by
  have hh := Law.pi_map (fun _ : J => Law.uniform (L → K))
    (fun _ v => dualWord c (pullWord l v))
  simp_rw [uniform_pulls c l hl] at hh
  rw [Law.uniform_pi,Law.uniform_pi] at hh
  have he := Law.map_equiv_uniform (concatenate J)
  rw [← hh,Law.map_comp] at he
  exact he

end Juntas.Decoding
