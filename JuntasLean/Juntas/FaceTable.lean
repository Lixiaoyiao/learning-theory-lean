import Juntas.AffineTable
import Juntas.OutputCircuit
import Juntas.StarFace

/-! Tensor products of the public one-coordinate tables realize
the three constrained coordinates, before the edges are repaired. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)


abbrev Atom (H q : ℕ) := Fin H × ZMod q
abbrev Maps (σ : Noise E B) (C q : ℕ) (X : Type) :=
  AffineTable (Domain σ C) X (Nine (ZMod q))

abbrev Cheap {W X : Type} [AddCommGroup W] (σ : Noise E B) (C q : ℕ)
    (T : AffineTable (Domain σ C) X W) (r : ℕ) :=
  T.Efficient (fun i : Domain σ C => i.val.w) (width E q) r

def scalar : AffineTable (Domain σ C) (Atom H q) (Tri (ZMod q)) where
  map p := word C (low q p.1) p.2
  weight i x := (realized σ m i).W x.1 * ((realized σ m i).rule x.1).w x.2
  valid _ := word_affine _ _ _
  nonneg i x := mul_nonneg (le_trans (by norm_num) ((realized σ m i).reserve x.1)) (Law.nonneg _ _)

def face : Maps σ C q (Tri (Atom H q)) :=
  (scalar σ m).product ((scalar σ m).product (scalar σ m))

def outer : Maps σ C q (Tri (Atom H q)) :=
  (face σ m).post (IsAffine.translate (((H:ZMod q),0,0),0,0))

theorem scalar_cost : Cheap σ C q (scalar σ m) 17 :=
  fun x => (centers σ m x.1).mul (rules σ m x.1 x.2) roomy

theorem face_cost : Cheap σ C q (face σ m) 19 :=
  (scalar_cost σ m).product ((scalar_cost σ m).product (scalar_cost σ m) roomy) roomy

theorem outer_cost : Cheap σ C q (outer σ m) 19 :=
  (face_cost σ m).post _

variable (i : Domain σ C)

theorem scalar_eval (g : ZMod q → ℝ) :
    (scalar σ m).integrate i (tripleLaw i.val) (embed3 σ q) (g ∘ testVal) =
      ∑ a, (realized σ m i).P a * g (low q a) := by
  rw [← (realized σ m i).formula g,integrate,Fintype.sum_prod_type]
  simp only [scalar,Law.mean,mul_sum,mul_assoc,Function.comp_apply]
  rfl

theorem face_eval (g : Tri (ZMod q) → ℝ) :
    (face σ m).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
      ∑ z, LWE.density (realized σ m i) z * g (low3 q z) := by
  let T := scalar σ m
  let v := embed3 σ q
  let μ := tripleLaw i.val
  change (T.product (T.product T)).integrate i (μ.prodLaw (μ.prodLaw μ))
      (Prod.map v (Prod.map v v)) _ = _
  rw [product_eval]
  have he (x : Tri (ZMod q)) :
      (T.product T).integrate i (μ.prodLaw μ) (Prod.map v v)
        (fun z => (g ∘ observe9 q) (x,z)) =
      ∑ b, (realized σ m i).P b * ∑ c, (realized σ m i).P c *
        g (testVal x,low q b,low q c) := by
    rw [product_eval]
    have h (y : Tri (ZMod q)) :
        T.integrate i μ v (fun z => (g ∘ observe9 q) (x,y,z)) =
        ∑ c, (realized σ m i).P c * g (testVal x,testVal y,low q c) :=
      scalar_eval σ m i (fun a => g (testVal x,testVal y,a))
    simp_rw [h]
    exact scalar_eval σ m i (fun b => ∑ c, (realized σ m i).P c * g (testVal x,b,low q c))
  simp_rw [he]
  have hh := scalar_eval σ m i (fun a => ∑ b, (realized σ m i).P b *
    ∑ c, (realized σ m i).P c * g (a,low q b,low q c))
  refine hh.trans ?_
  simp only [LWE.density,Fintype.sum_prod_type,low3,tripleMap,mul_sum,mul_assoc]

theorem outer_eval (g : Tri (ZMod q) → ℝ) :
    (outer σ m).integrate i (nineLaw (source σ i)) (input9 σ q) (g ∘ observe9 q) =
      ∑ z, LWE.density (realized σ m i) z * g (high1 q z) := by
  let d : Nine (ZMod q) := (((H:ZMod q),0,0),0,0)
  let f (x : Tri (ZMod q)) : Tri (ZMod q) := (x.1+H,x.2)
  have he (x) : observe9 q (x+d) = f (observe9 q x) := by
    ext <;> simp [d,f,observe9,tripleMap,testVal]
    ring
  have ht : (g ∘ observe9 q) ∘ (fun x => x+d) = (g ∘ f) ∘ observe9 q :=
    funext fun x => congrArg g (he x)
  unfold outer
  rw [post_eval,ht]
  exact face_eval σ m i (g ∘ f)

end Juntas.LWE.Template
