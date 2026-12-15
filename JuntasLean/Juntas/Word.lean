import Juntas.Geometry
import Juntas.Classes

/-! The scalar affine map with a quadratic residual. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {R : Type} [CommRing R]

def testVal (x : Tri R) := x.1 - x.2.1*x.2.2
def radixRing (C : ℕ) (e : Tri R) := e.1 + C*e.2.1 + (C:R)^2*e.2.2

def word (C : ℕ) (a D : R) (e : Tri R) : Tri R :=
  (a + e.2.2,radixRing C e,e.2.1-D*radixRing C e)

theorem word_affine (C : ℕ) (a D : R) : IsAffine (word C a D) := by
  constructor
  · intro x y h
    have h₁ : a + x.2.2 = a + y.2.2 := congrArg Prod.fst h
    have h₂ : radixRing C x = radixRing C y := congrArg (fun t => t.2.1) h
    have h₃ : x.2.1-D*radixRing C x = y.2.1-D*radixRing C y := congrArg (fun t => t.2.2) h
    have h₄ := add_left_cancel h₁
    rw [h₂] at h₃
    have h₅ := sub_left_inj.mp h₃
    rw [radixRing,radixRing,h₄,h₅] at h₂
    exact Prod.ext (add_right_cancel (add_right_cancel h₂)) (Prod.ext h₅ h₄)
  intro x y
  ext <;> simp [word,radixRing] <;> ring

theorem word_zero (C : ℕ) (a D : R) : testVal (word C a D 0) = a := by
  simp [testVal,word,radixRing]

def jitter (u v : R) (x : Tri R) : Tri R :=
  (x.1+u*x.2.2+v*x.2.1+u*v, x.2.1+u, x.2.2+v)

theorem jitter_affine (u v : R) : IsAffine (jitter u v) := by
  constructor
  · intro x y h
    have hy : x.2.1 + u = y.2.1 + u := congrArg (fun t => t.2.1) h
    have hz : x.2.2 + v = y.2.2 + v := congrArg (fun t => t.2.2) h
    have hx := congrArg Prod.fst h
    have h₁ := add_right_cancel hy
    have h₂ := add_right_cancel hz
    simp only [jitter,h₁,h₂,add_left_inj] at hx
    exact Prod.ext hx (Prod.ext h₁ h₂)
  intro x y
  ext <;> simp [jitter] <;> ring

def putVal (a : R) (z : R × R) : Tri R := (a + z.1*z.2,z)

theorem jitter_formula (u v : R) (x : Tri R) :
    jitter u v x = putVal (testVal x) (x.2.1+u,x.2.2+v) := by
  simp only [jitter,putVal,testVal]
  congr 1
  ring

@[simp] theorem read_put (a : R) (z : R × R) : testVal (putVal a z) = a := by
  simp [testVal,putVal]

theorem jitter_uniform [Fintype R] (x : Tri R) (g : Tri R → ℝ) :
    avg (fun z : R × R => g (jitter z.1 z.2 x)) = avg (fun z => g (putVal (testVal x) z)) := by
  apply avg_equiv (Equiv.addLeft x.2)
  intro z
  rw [jitter_formula]
  rfl

variable {B C H q : ℕ} {E : Type} [Fintype E] (σ : Noise E B)

def toRing (q : ℕ) (x : E) : ZMod q := σ.digit x

def embed3 (q : ℕ) := tripleMap (toRing σ q)
def input9 (q : ℕ) := tripleMap (embed3 σ q)

theorem embed_zero (q : ℕ) : embed3 σ q (rep3 σ.z) = 0 := by
  simp [embed3,tripleMap,toRing,rep3]

theorem above_zero (q : ℕ) : input9 σ q (rep3 (rep3 σ.z)) = 0 := by
  change (embed3 σ q (rep3 σ.z),embed3 σ q (rep3 σ.z),embed3 σ q (rep3 σ.z)) = _
  rw [embed_zero]
  rfl

theorem displacement (C q : ℕ) (a : ZMod q) (D : ℤ) (e : Tri E) :
    testVal (word C a (D:ZMod q) (embed3 σ q e)) =
      a + (offset C D (σ.digits e) : ZMod q) := by
  simp only [word,testVal,radixRing,embed3,toRing,offset,radix,Noise.digits,tripleMap]
  push_cast
  ring

theorem displacement_mod (C : ℕ) (a : Fin H) (e : Tri E) (i : Fin (C^23)) :
    (offset C (drift C a i) (σ.digits e) : ZMod C) = (offset C 0 (σ.digits e) : ZMod C) := by
  have hz : (drift C a i : ZMod C) = 0 := by
    have he : (spread C i : ZMod C) = 0 := by
      unfold spread
      push_cast
      rw [ZMod.natCast_self]
      simp
    unfold drift
    split <;> simp [he]
  rw [offset,offset]
  push_cast
  rw [hz]

end Juntas.LWE
