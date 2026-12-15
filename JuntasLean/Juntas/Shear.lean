import Juntas.Word
import Mathlib.Tactic.LinearCombination

/-! The free coordinate has pivot 1+2u and even random coefficients
on the other eight errors. This restricted shear family already
annihilates every nonzero error after centering modulo C. -/
noncomputable section
open Finset
namespace Juntas.LWE
variable {R : Type} [CommRing R]

def dot3 (v x : Tri R) := v.1*x.1 + v.2.1*x.2.1 + v.2.2*x.2.2
def dot9 (v x : Nine R) := dot3 v.1 x.1 + dot3 v.2.1 x.2.1 + dot3 v.2.2 x.2.2
def freeWord (v : Nine R) (a : R) (x : Nine R) : Tri R :=
  (a + x.1.1 + 2*dot9 v x,x.1.2.1,x.1.2.2)
def shear (C : ℕ) (v : Nine R) (a b c D F : R) (x : Nine R) : Nine R :=
  (freeWord v a x,word C b D x.2.1,word C c F x.2.2)

theorem free_inj {v : Nine R} (h : IsUnit (1+2*v.1.1)) (a : R) {x y : Nine R}
    (he : freeWord v a x = freeWord v a y) (ht : x.2 = y.2) : x = y := by
  have hk := congrArg Prod.snd he
  change x.1.2 = y.1.2 at hk
  refine Prod.ext (Prod.ext (h.mul_left_cancel ?_) hk) ht
  have hh := congrArg Prod.fst he
  simp only [freeWord,dot9,dot3,hk,ht] at hh
  linear_combination hh

theorem shear_affine (C : ℕ) (v : Nine R) (a b c D F : R) (h : IsUnit (1+2*v.1.1)) :
    IsAffine (shear C v a b c D F) := by
  constructor
  · intro x y he
    apply free_inj h a (congrArg Prod.fst he)
    exact ((word_affine C b D).prod (word_affine C c F)).1 (congrArg Prod.snd he)
  intro x y
  apply Prod.ext
  · change freeWord v a (x+y) = freeWord v a x + freeWord v a y - freeWord v a 0
    ext <;> simp [freeWord,dot9,dot3]
    ring
  exact ((word_affine C b D).prod (word_affine C c F)).2 x.2 y.2

def offsetFree (v x : Nine R) := x.1.1 + 2*dot9 v x - x.1.2.1*x.1.2.2

theorem read_free (v : Nine R) (a : R) (x : Nine R) :
    testVal (freeWord v a x) = a + offsetFree v x := by
  simp only [offsetFree,testVal,freeWord]
  ring

theorem dot9_add (v w x : Nine R) : dot9 (v+w) x = dot9 v x + dot9 w x := by
  simp [dot9,dot3]
  ring

theorem dot9_scale (s : R) (v x : Nine R) : dot9 (s • v) x = s * dot9 v x := by
  simp [dot9,dot3]
  ring

theorem offset_translate (r : R) (v w x : Nine R) :
    offsetFree (v+r • w) x = offsetFree v x + r * (2*dot9 w x) := by
  rw [offsetFree,offsetFree,dot9_add,dot9_scale]
  ring

variable {B C H q : ℕ} {E : Type} [Fintype E] (σ : Noise E B) (m : Moduli B C H q)

include m in
theorem dot3_hits {x : Tri E} (hx : x ≠ rep3 σ.z) :
    ∃ v : Tri (ZMod q), 2 * dot3 v (embed3 σ q x) = C := by
  have h (a : E) (ha : a ≠ σ.z) : ∃ u : ZMod q, 2*toRing σ q a*u = C :=
    m.small_multiple _ ((σ.zero _).not.mpr ha) (σ.bound a)
  obtain ⟨a,b,c⟩ := x
  by_cases ha : a = σ.z
  · by_cases hb : b = σ.z
    · have hc : c ≠ σ.z := by rintro rfl; apply hx; rw [ha,hb]; rfl
      obtain ⟨u,hu⟩ := h c hc
      refine ⟨(0,0,u),?_⟩
      simpa [dot3,embed3,tripleMap,mul_assoc,mul_comm u] using hu
    obtain ⟨u,hu⟩ := h b hb
    refine ⟨(0,u,0),?_⟩
    simpa [dot3,embed3,tripleMap,mul_assoc,mul_comm u] using hu
  obtain ⟨u,hu⟩ := h a ha
  refine ⟨(u,0,0),?_⟩
  simpa [dot3,embed3,tripleMap,mul_assoc,mul_comm u] using hu

@[simp] theorem dot3_zero (x : Tri R) : dot3 0 x = 0 := by simp [dot3]
@[simp] theorem offset_zero (v : Nine R) : offsetFree v 0 = 0 := by
  simp [offsetFree,dot9,dot3]

include m in
theorem dot9_hits {x : Nine E} (hx : x ≠ rep3 (rep3 σ.z)) :
    ∃ v : Nine (ZMod q), 2 * dot9 v (input9 σ q x) = C := by
  obtain ⟨a,b,c⟩ := x
  have he : input9 σ q (a,b,c) = (embed3 σ q a,embed3 σ q b,embed3 σ q c) := rfl
  by_cases ha : a = rep3 σ.z
  · by_cases hb : b = rep3 σ.z
    · have hc : c ≠ rep3 σ.z := by rintro rfl; apply hx; rw [ha,hb]; rfl
      obtain ⟨u,hu⟩ := dot3_hits σ m hc
      exact ⟨(0,0,u),by simp [he,dot9,hu]⟩
    obtain ⟨u,hu⟩ := dot3_hits σ m hb
    exact ⟨(0,u,0),by simp [he,dot9,hu]⟩
  obtain ⟨u,hu⟩ := dot3_hits σ m ha
  exact ⟨(u,0,0),by simp [he,dot9,hu]⟩

end Juntas.LWE
