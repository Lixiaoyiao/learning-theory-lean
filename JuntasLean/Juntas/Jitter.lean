import Juntas.StarEdge

/-! Lifting any attainable residual distribution to complete words.
The auxiliary coefficients are sampled independently of the errors. -/
noncomputable section
open Finset
namespace Juntas.LWE
variable {R : Type} [CommRing R]
abbrev Pads (R : Type) := Tri (R × R)

def project (x : Nine R) : Tri R := tripleMap testVal x
def extra (x : Nine R) : Pads R := tripleMap Prod.snd x

def fill (x : Tri R) (y : Pads R) : Nine R :=
  (putVal x.1 y.1,putVal x.2.1 y.2.1,putVal x.2.2 y.2.2)

@[simp] theorem project_fill (t : Tri R) (y : Pads R) : project (fill t y) = t := by
  simp [project,fill,tripleMap]

def decompose (R : Type) [CommRing R] : (Tri R × Pads R) ≃ Nine R where
  toFun z := fill z.1 z.2
  invFun x := (project x,extra x)
  left_inv z := by simp only [project_fill]; rfl
  right_inv x := by simp [fill,project,extra,testVal,putVal,tripleMap]

def maskWord (y : Pads R) (x : Nine R) : Nine R :=
  (jitter y.1.1 y.1.2 x.1, jitter y.2.1.1 y.2.1.2 x.2.1,
    jitter y.2.2.1 y.2.2.2 x.2.2)

theorem mask_affine (y : Pads R) : IsAffine (maskWord y) :=
  (jitter_affine _ _).prod ((jitter_affine _ _).prod (jitter_affine _ _))

theorem mask_formula (y : Pads R) (x : Nine R) :
    maskWord y x = fill (project x) (extra x + y) := by
  simp only [maskWord,jitter_formula]
  rfl

theorem mask_sum [Fintype R] (x : Nine R) (g : Nine R → ℝ) :
    ∑ y, g (maskWord y x) = ∑ y, g (fill (project x) y) := by
  apply Fintype.sum_equiv (Equiv.addLeft (extra x))
  intro y
  rw [mask_formula]
  rfl

theorem fill_attain {E : Type} [Fintype E] [Fintype R] {μ : Law E}
    {v : E → Nine R} {P : Functional (Tri R)}
    (h : Attain μ v project P) :
    Attain μ v id (fun g => P (fun t => ∑ y, g (fill t y))) := by
  apply h.transfer (fun g t => ∑ y, g (fill t y))
  intro L hL
  have hm (y : Pads R) :
      Attain μ v (id : Nine R → Nine R)
        (fun g => μ.mean (fun e => g (maskWord y (L (v e))))) :=
    Attain.single ((mask_affine y).comp hL)
  apply (Attain.sum hm).congr
  intro g
  simp_rw [← mask_sum]
  rw [Law.mean_sum]

theorem split_sum [Fintype R] (g : Nine R → ℝ) :
    ∑ x, g x = ∑ t, ∑ y, g (fill t y) := by
  rw [← (decompose R).sum_comp,Fintype.sum_prod_type]
  rfl

end Juntas.LWE
