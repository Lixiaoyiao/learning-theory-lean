import Juntas.NineBits
import Juntas.AffineSampler
import Juntas.Spectral

/-! The last paragraph after Proposition 29, on the very same
arithmetic simulation used in the finite-precision reduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Encoding
open Arithmetic Spectral
variable {B H q d b k L : ℕ} [NeZero q] {μ : Law (Small L)}
    {J α : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
def binary (A : Encoding μ B H q b k d J α)
    (perm : Axis × Fin b ≃ Fin (9*b)) (eqn : q = 2^b) :
    Encoding μ B H q b k d J α := by
  subst q
  exact { A with φ := (Arithmetic.word b).trans (Equiv.arrowCongr perm (Equiv.refl _)) }

variable (A : Encoding μ B H q b k d J α)
    (β : Axis × Fin b ≃ Fin (9*b)) (hb : q = 2^b)

def arranged :=
  (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Option J)) β) (Equiv.refl _)).trans A.e

omit [DecidableEq α] in
theorem coordinates (A : Encoding μ B H (2^b) b k d J α) (S : Finset J) :
    (A.binary β rfl).target S = rowFn (A.arranged β) (Arithmetic.word b) (label H) S := by
  rfl

theorem binary_order (S : Finset J) (hk : 1 ≤ S.card) :
    Witnessed ((A.binary β hb).target S) (9*b+9*S.card+1) := by
  subst q
  rw [coordinates]
  exact nine_witness _ _ _ hk

theorem attack (S : Finset J) (hs : S.card = k) (hk : 1 ≤ k) :
    let F := (A.binary β hb).target S
    let R := 9*b*(k+1)
    ((sparse (μ.map (fun x => (x.val:ZMod q))) S).iid 9).bind (A.binary β hb).ideal = labeled F ∧
    (∀ s, hat (signBit ∘ F) s ≠ 0 → 1/(2:ℝ)^R ≤ |hat (signBit ∘ F) s|) ∧
    2/3 ≤ mass (fun z : (Fin (count (Fintype.card α) R) → Cube α) ×
      (Fin (draws R) → Cube α) =>
        recover (9*b+9*k+1) R z.1 (F ∘ z.1) z.2 (F ∘ z.2) = F) := by
  obtain ⟨hf,he⟩ := (A.binary β hb).planted S hs
  have hw := A.binary_order β hb S (by omega)
  rw [hs] at hw
  exact ⟨he,fun _ => coefficient_lower hf,exact_learning hf hw⟩

end Juntas.LWE.Encoding
