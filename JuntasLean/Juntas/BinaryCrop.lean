import Juntas.Crop

/-! Unsigned row replacement is the identity signed correction. The
remaining challenge columns are obtained by a literal projection. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {B I O : Type} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def unsigned (μ : Law (Bin I)) : Signed (· + ·) μ μ where
  k x := if x = 0 then 1 else 0
  total := by simp
  correct y := by
    have hn (x : Bin I) : x+x = 0 := by
      funext i
      exact (by decide : ∀ v : F2, v+v=0) (x i)
    have he (x : Bin I) : x+y = 0 ↔ x = y := by
      constructor
      · intro h
        exact add_right_cancel (h.trans (hn y).symm)
      rintro rfl
      exact hn _
    simp [he]
  left x y := by
    funext i
    exact (by decide : ∀ u v : F2, u+(u+v)=v) _ _
  right y x := by
    funext i
    exact (by decide : ∀ u v : F2, u+v+v=u) _ _

theorem no_price (μ : Law (Bin I)) : absMass (unsigned μ).k = 1 := by
  simp [absMass,unsigned,apply_ite abs]

def takeBits (e : Arrangement I O B) : Bin B →ₗ[F2] Bin I where
  toFun z := fun i => z (e (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype B] [Fintype I] [Fintype O] [DecidableEq B] [DecidableEq I] [DecidableEq O] in
theorem take_all (e : Arrangement I O B) : Function.Surjective (takeBits e) := by
  intro y
  refine ⟨(ungroup e F2).symm (y,0),?_⟩
  funext i
  simp [takeBits,ungroup]

variable {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)

theorem take_error (e : Arrangement I O B) :
    (binaryNoise p h₀ h₁ B).map (takeBits e) = binaryNoise p h₀ h₁ I := by
  let first := fun z : Cube B => (ungroup e Bool z).1
  have hh : (errors B p h₀ h₁).map first = errors I p h₀ h₁ := by
    have he := iid_ungroup e (coin p h₀ h₁)
    apply Law.ext_mean
    intro f
    have ht := congrArg (fun q => Law.mean q (fun z => f z.1)) he
    dsimp only at ht
    rw [Law.mean_map,Law.mean_prodLaw] at ht
    simp only [Law.mean_const] at ht
    rw [Law.mean_map]
    exact ht
  rw [binaryNoise,binaryNoise,← hh,Law.map_comp,Law.map_comp]
  rfl

end Juntas.XOR
