import Juntas.XorIdeal
import Juntas.BinaryCrop

/-! Sampling an XOR row uses just A and the given syndrome. The hidden
support only occurs on the right of the distributional identity. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {N J O D : Type} [DecidableEq N] [Fintype N] [DecidableEq J] [Fintype J]
    [DecidableEq O] [Fintype O] [DecidableEq D] [Fintype D]
    (e : Arrangement J O N) {p η : ℝ} {k : ℕ} (h : Valid p η k)
    (A : N → Bin D)

def sample (A : N → Bin D) (v : Bin D) (z : Cube N) (b : Bool) (s : Bin D) :=
  (binBits N (binMatrix A s + (binBits N).symm z),digit2 (binRead s v) ^^ b)

def publicRows (A : N → Bin D) (v : Bin D) :=
  (errors N p h.nonneg (by linarith [h.small])).bind fun z =>
    (coin (extra p η k) h.extra_pos h.extra_le).bind fun b =>
      (Law.uniform (Bin D)).map (sample A v z b)

def identity (_z : Cube J × Bool) := LinearEquiv.refl F2 (Bin O)

omit [Fintype N] [DecidableEq O] [Fintype O] [DecidableEq D] in
theorem sample_eq (z : Cube N) (b : Bool) (s : Bin D) :
    sample A (plantedSum A (location e)) z b s =
    observe e ((ungroup e Bool z).1,b) (binMatrix (selected e A) s)
      (binMatrix (unused e A) s + (binBits O).symm (ungroup e Bool z).2) := by
  refine Prod.ext ?_ ?_
  · apply (ungroup e Bool).injective
    change ungroup e Bool _ = ungroup e Bool (reassemble e _)
    unfold reassemble
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  change (digit2 (binRead s (plantedSum A (location e))) ^^ b) = _
  rw [public_bit e]
  rfl

theorem public_law :
    publicRows h A (plantedSum A (location e)) =
      realRows (bitsError J h) (identity (O := O)) (observe e)
        (binaryNoise p h.nonneg (by linarith [h.small]) O)
        (binMatrix (selected e A)) (binMatrix (unused e A)) := by
  apply Law.ext_mean
  intro g
  let μ := coin p h.nonneg (by linarith [h.small])
  let ρ := coin (extra p η k) h.extra_pos h.extra_le
  let F (z : Cube J × Cube O) (b : Bool) (s : Bin D) :=
    g (observe e (z.1,b) (binMatrix (selected e A) s)
      (binMatrix (unused e A) s + (binBits O).symm z.2))
  let P (z : Cube J × Cube O) := ρ.mean (fun b => (Law.uniform (Bin D)).mean (F z b))
  have he : ((Law.piLaw fun _ : N => μ).map (ungroup e Bool)).mean P =
      (realRows (bitsError J h) (identity (O := O)) (observe e)
        (binaryNoise p h.nonneg (by linarith [h.small]) O)
        (binMatrix (selected e A)) (binMatrix (unused e A))).mean g := by
    rw [iid_ungroup,Law.mean_prodLaw]
    simp only [bitsError,errors,realRows,binaryNoise,Law.mean_bind,Law.mean_map,Law.mean_prodLaw]
    apply congrArg (Law.piLaw fun _ : J => μ).mean
    funext a
    unfold P
    rw [Law.mean_comm]
    apply congrArg ρ.mean
    funext b
    rw [Law.mean_comm]
    rfl
  rw [← he,Law.mean_map,publicRows]
  simp only [Law.mean_bind,Law.mean_map,sample_eq]
  rfl

end Juntas.XOR
