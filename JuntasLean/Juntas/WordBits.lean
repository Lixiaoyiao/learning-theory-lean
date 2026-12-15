import Juntas.AffineRows
import Juntas.Layout
import Juntas.SparseWitness

/-! Whole-word encoding and padding. Arbitrary fixed bijections of a
word with a u-bit cube are allowed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {J ι κ α W : Type} [AddCommGroup W]
    (e : Layout ι J κ α) (φ : W ≃ Cube ι)

def packRows : (Rows W J × Cube κ) ≃ Cube α :=
  (Equiv.prodCongr (Equiv.prodCongr (Equiv.piCongrRight fun _ => φ) φ)
    (Equiv.refl _)).trans e.pack

def decodeRow (x : Cube α) := ((packRows e φ).symm x).1
def rowFn (F : W → Bool) (S : Finset J) : Cube α → Bool :=
  fun x => colTarget F S (decodeRow e φ x)

theorem read_rows (F : W → Bool) (S : Finset J) (x : Rows W J × Cube κ) :
    rowFn e φ F S (packRows e φ x) = colTarget F S x.1 := by
  simp [rowFn,decodeRow]

variable [Fintype ι] [DecidableEq α]

theorem row_junta (F : W → Bool) (S : Finset J) {r : ℕ}
    (hr : Fintype.card ι * (S.card+1) ≤ r) : IsJunta (rowFn e φ F S) r := by
  refine ⟨positions (e.family S),by rw [e.family_size]; exact hr,?_⟩
  intro x y h
  have he (i) : e (.inl (none,i)) ∈ positions (e.family S) :=
    mem_positions.mpr ⟨e.block S i,mem_image_of_mem _ (mem_univ i),e.response_mem _ _⟩
  have hb (j) (hj : j ∈ S) (i) : e (.inl (some j,i)) ∈ positions (e.family S) :=
    mem_positions.mpr ⟨e.block S i,mem_image_of_mem _ (mem_univ i),
      mem_insert_of_mem (mem_image_of_mem _ hj)⟩
  have hy : (decodeRow e φ x).2 = (decodeRow e φ y).2 :=
    congrArg φ.symm (funext fun i => h _ (he i))
  have hx (j) (hj : j ∈ S) : (decodeRow e φ x).1 j = (decodeRow e φ y).1 j :=
    congrArg φ.symm (funext fun i => h _ (hb j hj i))
  unfold rowFn colTarget
  rw [hy,sum_congr rfl hx]

variable [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq ι]
    {E : Type} [Fintype E] {μ : Law E} {v : E → W} {F : W → Bool}
    (T : ExactCode μ v F)

def ExactCode.padded (x : Rows W J) := (T.encode x).bind (padExample (packRows e φ))

omit [Fintype ι] [DecidableEq ι] in
theorem padded_planted (S : Finset J) :
    (noisyRows μ v S).bind (T.padded e φ) = labeled (rowFn e φ F S) := by
  unfold ExactCode.padded
  rw [← Law.bind_assoc,T.planted]
  exact pad_labeled _ (read_rows e φ F S)

omit [Fintype ι] [DecidableEq ι] in
theorem padded_null :
    (Law.uniform _).bind (T.padded e φ) = Law.uniform _ := by
  unfold ExactCode.padded
  rw [← Law.bind_assoc,T.null]
  exact pad_uniform _


variable {H Ω : Type} [Fintype H] [Fintype Ω] (ν : Law Ω)
    (eval : H → Cube α → Ω → Bool) {m : ℕ} (A : Learner (Cube α) H m)

omit [DecidableEq ι] in
theorem code_gap (S : Finset J) {r : ℕ} (hr : Fintype.card ι * (S.card+1) ≤ r)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3 ≤ success ν eval A (labeled f) (1/4)) :
    1/2 < ((noisyRows μ v S).iid (m+400)).mean (sourceTest ν eval A (T.padded e φ) 400) -
      ((Law.uniform _).iid (m+400)).mean (sourceTest ν eval A (T.padded e φ) 400) := by
  rw [source_mean,source_mean,padded_planted,padded_null]
  apply validation_gap (δ := 1/8) _ _ _ (by norm_num) (by norm_num) (by norm_num)
  rw [show (3:ℝ)/8-1/8 = 1/4 by norm_num]
  linarith [hs _ (row_junta e φ F S hr)]

end Juntas
