import Juntas.StarEdge

/-! Cyclic relabeling and the product parts of the star law. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {X : Type} {C H B q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (A : Half σ C H q)

def rot (x : Tri X) : Tri X := (x.2.1,x.2.2,x.1)
def rev (x : Tri X) : Tri X := (x.2.2,x.1,x.2.1)
def turn (X : Type) : Equiv.Perm (Tri X) := ⟨rot,rev,fun _ => rfl,fun _ => rfl⟩
@[simp] theorem rev_rot (x : Tri X) : rev (rot x) = x := rfl
@[simp] theorem rot_rev (x : Tri X) : rot (rev x) = x := rfl

theorem rot_affine [AddCommGroup X] : IsAffine (rot (X := X)) := by
  exact ⟨(turn X).injective,fun x y => by simp [rot]⟩

theorem rev_affine [AddCommGroup X] : IsAffine (rev (X := X)) := by
  exact ⟨(turn X).symm.injective,fun x y => by simp [rev]⟩

theorem rotate_sum [Fintype X] (g : Tri X → ℝ) :
    (∑ z, g z) = ∑ z, g (rot z) := (Equiv.sum_comp (turn X) g).symm

theorem reverse_sum [Fintype X] (g : Tri X → ℝ) :
    (∑ z, g z) = ∑ z, g (rev z) := (Equiv.sum_comp (turn X).symm g).symm

omit [NeZero q] in
theorem can_rotate {S : Tri (Fin H) → Functional (Tri (ZMod q))}
    (h : Can9 σ q (fun g => ∑ z, S z g)) :
    Can9 σ q (fun g => ∑ z, S (rot z) (g ∘ rev)) := by
  apply (h.post (o' := observe9 q) rev_affine rev (fun _ => rfl)).congr
  intro g
  exact rotate_sum _

omit [NeZero q] in
theorem can_reverse {S : Tri (Fin H) → Functional (Tri (ZMod q))}
    (h : Can9 σ q (fun g => ∑ z, S z g)) :
    Can9 σ q (fun g => ∑ z, S (rev z) (g ∘ rot)) := by
  apply (h.post (o' := observe9 q) rot_affine rot (fun _ => rfl)).congr
  intro g
  exact reverse_sum _

theorem half_attain :
    Attain (tripleLaw σ.μ) (embed3 σ q) testVal
      (fun g => ∑ a, A.P a * g (low q a)) := by
  let P (a : Fin H) (D : ZMod q) (g : ZMod q → ℝ) :=
    (tripleLaw σ.μ).mean fun e => g (testVal (word C (low q a) D (embed3 σ q e)))
  have ha (a D) : Attain (tripleLaw σ.μ) (embed3 σ q) testVal (P a D) :=
    Attain.single (word_affine _ _ _)
  have hb (a) : Attain (tripleLaw σ.μ) (embed3 σ q) testVal
      (fun g => A.W a * (A.rule a).mean fun D => P a D g) :=
    Attain.scale (le_trans (by norm_num) (A.reserve a))
      (Attain.average _ (P := P a) fun D _ => ha a D)
  exact (Attain.sum hb).congr A.formula

def low3 (q : ℕ) (z : Tri (Fin H)) := tripleMap (low q) z
def high1 (q : ℕ) (z : Tri (Fin H)) := (high q z.1,low q z.2.1,low q z.2.2)
def density (z : Tri (Fin H)) := A.P z.1 * A.P z.2.1 * A.P z.2.2

theorem central_face :
    Can9 σ q (fun g => ∑ z, density A z * g (low3 q z)) := by
  have h := half_attain A
  have hp := h.product (h.product h)
  apply hp.congr
  intro g
  simp only [Fintype.sum_prod_type,density,low3,tripleMap,mul_sum,mul_assoc]

theorem outer_face :
    Can9 σ q (fun g => ∑ z, density A z * g (high1 q z)) := by
  let d : Nine (ZMod q) := (((H:ZMod q),0,0),0,0)
  let f (x : Tri (ZMod q)) : Tri (ZMod q) := (x.1+H,x.2)
  have he (x) : observe9 q (x+d) = f (observe9 q x) := by
    ext <;> simp [d,f,observe9,tripleMap,testVal]
    ring
  exact (central_face A).post (IsAffine.translate d) f he

end Juntas.LWE
