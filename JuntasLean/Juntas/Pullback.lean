import Juntas.FourierFactor
import Juntas.SpectralCount
import Juntas.PaddedImmunity
import Juntas.Arrangement

/-! Pullback of a nonconstant Walsh coefficient to the active positions,
allowing a completely arbitrary bit permutation and padding. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {K N L J O α κ : Type} [Field K] [Module F2 K]
    [Fintype N] [Fintype L] [DecidableEq L] [Fintype J] [Fintype O]
    [Fintype α] [DecidableEq α] (c : Codec K) (w : Wire N L κ α)
    (Z : N → L → K)

def residual (a : Cube α) :=
  let z := ((pack c w).symm a).1
  z.2 + applyRows Z z.1

def injectY (y : L → K) := pack c w ((0,y),zeros κ)

omit [Module F2 K] [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α] in
theorem residual_add (a b : Cube α) : residual c w Z (shift a b) =
    residual c w Z a + residual c w Z b := by
  have hu : ((pack c w).symm (shift a b)).1 =
      ((pack c w).symm a).1 + ((pack c w).symm b).1 := by
    apply Prod.ext
    · funext i; exact c.decode_add _ _
    funext i; exact c.decode_add _ _
  have hl (x y : N → K) : applyRows Z (x+y) = applyRows Z x + applyRows Z y := by
    simp [applyRows,add_smul,sum_add_distrib]
  simp only [residual,hu,Prod.snd_add,Prod.fst_add,hl]
  abel

omit [Module F2 K] [Fintype L] [DecidableEq L] [Fintype N] [Fintype α] [DecidableEq α] in
theorem injection_add (x y : L → K) :
    injectY c w (x+y) = shift (injectY c w x) (injectY c w y) := by
  funext i
  obtain ⟨a,rfl⟩ := w.surjective i
  rcases a with ⟨_|_,_⟩|a <;> simp [injectY,pack,c.add,c.zero,shift,zeros]

omit [Module F2 K] [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α] in
theorem injection_right (x : L → K) : residual c w Z (injectY c w x) = x := by
  simp [residual,injectY,applyRows]

omit [Module F2 K] [Fintype L] [DecidableEq L] [Fintype α] in
theorem input_direction (i : N) (j : Bits) :
    residual c w Z (unitBit (w (.inl (.inl i,j)))) =
      c.bits.symm (unitBit j) • Z i := by
  classical
  let a := unitBit (w (.inl (.inl i,j)))
  have hy : ((pack c w).symm a).1.2 = 0 := by
    funext l
    have he : (fun t => a (w (.inl (.inr l,t)))) = zeros Bits := by
      funext t; simp [a,unitBit,zeros]
    exact (congrArg c.bits.symm he).trans c.decode_zero
  have hx (k : N) : ((pack c w).symm a).1.1 k =
      if k = i then c.bits.symm (unitBit j) else 0 := by
    change c.bits.symm (fun t => a (w (.inl (.inl k,t)))) = _
    by_cases h : k = i
    · subst k
      rw [if_pos rfl]
      apply congrArg c.bits.symm
      funext t; simp [a,unitBit]
    rw [if_neg h,← c.decode_zero]
    apply congrArg c.bits.symm
    funext t; simp [a,unitBit,h,zeros]
  change residual c w Z a = _
  simp [residual,hy,applyRows,hx,ite_smul]

def position (e : Arrangement J O N) (p : J × Bits) :=
  w (.inl (.inl (e (.inl p.1)),p.2))

omit [DecidableEq α] [Fintype α] [Fintype N] [Fintype J] [Fintype O] [Fintype L]
    [DecidableEq L] in
theorem position_inj (e : Arrangement J O N) : Function.Injective (position w e) := by
  intro x y h
  simpa [position,Prod.ext_iff] using h

variable [DecidableEq K] [DecidableEq J]
def HighOrder (f : BoolFn α) (k : ℕ) :=
  ∀ s : Cube α, s ≠ zeros _ → hat (signBit ∘ f) s ≠ 0 → 512*k ≤ 10*wt s

omit [Fintype O] in
theorem spectral_order (H : J → L → K) (e : Arrangement J O N) (h : Heavy c H) :
    HighOrder (predicate c w (place e H) (systematic H)) (Fintype.card J) := by
  let A := place e H
  intro s hs hh
  let g := signBit ∘ member c (systematic H)
  obtain ⟨l,hl,he⟩ := factor_character (residual c w A) (injectY c w)
    (residual_add c w A) (injection_add c w) (injection_right c w A) c.two_vec g hs hh
  have ht (p : J × Bits) : pullArray c l H p = s (position w e p) := by
    have hx := he (position w e p)
    unfold position at hx
    rw [input_direction,show A (e (.inl p.1)) = H p.1 from selected_place e H _] at hx
    exact hx
  have hle : wt (pullArray c l H) ≤ wt s := by
    apply card_le_card_of_injOn (position w e)
    · intro p hp
      exact mem_supp.mpr ((ht p).symm.trans (mem_supp.mp hp))
    exact (position_inj w e).injOn
  exact (h l hl).trans (Nat.mul_le_mul_left _ hle)

end Juntas.Decoding
