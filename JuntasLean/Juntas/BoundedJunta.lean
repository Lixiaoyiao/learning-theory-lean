import Juntas.Consistent
import Juntas.Containment

/-! Enumeration by r slots, allowing repetitions and padding. The
cardinality bound is (n+1)^r 2^(2^r) without a hidden constant. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.PAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r m : ℕ}

def readSlots (p : Fin r → Option ι) (x : Cube ι) : Cube (Fin r) :=
  fun j => match p j with
  | none => false
  | some i => x i

def smallClass (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  (univ : Finset ((Fin r → Option ι) × (Cube (Fin r) → Bool))).image
    fun z => z.2 ∘ readSlots z.1

theorem count_small :
    (smallClass ι r).card ≤ (Fintype.card ι+1)^r * 2^(2^r) := by
  unfold smallClass
  refine card_image_le.trans ?_
  simp [Cube]

theorem listed {f : Cube ι → Bool} (h : IsJunta f r) : f ∈ smallClass ι r := by
  obtain ⟨S,hS,he⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin r) by simpa using hS)
  let p := Function.extend e (fun j => some j.val) (fun _ => none)
  let x : Cube (Fin r) → Cube ι := fun z j => if h : j ∈ S then z (e ⟨j,h⟩) else false
  refine mem_image.mpr ⟨(p,f ∘ x),mem_univ _,?_⟩
  funext y
  change f (x (readSlots p y)) = f y
  apply he
  intro i hi
  simp [x,readSlots,p,hi,e.injective.extend_apply]

def fitSmall (r : ℕ) (z : Fin m → Example (Cube ι)) : Cube ι → Bool :=
  if h : ∃ f ∈ smallClass ι r, fits f z then h.choose else fun _ => false

theorem bounded_junta {f : Cube ι → Bool} (hf : IsJunta f r) (m : ℕ) (ε : ℝ) :
    1-((Fintype.card ι:ℝ)+1)^r * 2^(2^r:ℕ) * exp (-(m:ℝ)*ε) ≤
      ((labeled f).iid m).prob (fun z => error (labeled f) (fitSmall r z) ≤ ε) := by
  have hc : ((smallClass ι r).card:ℝ) ≤ ((Fintype.card ι:ℝ)+1)^r * 2^(2^r:ℕ) := by
    exact_mod_cast count_small (ι := ι) (r := r)
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (exp_pos _).le) 1)
    (consistent_uniform _ _ _ ?_)
  intro z hz
  have h : ∃ g ∈ smallClass ι r, fits g z := ⟨f,listed hf,hz⟩
  rw [fitSmall,dif_pos h]
  exact h.choose_spec

omit [Fintype ι] in
theorem bounded_tree (T : DecisionTree ι) (h : T.leaves ≤ r+1) :
    IsJunta (fun x => DecisionTree.run x T) r := by
  exact ⟨T.reads,by have := T.read_bound; omega,T.dep⟩

end Juntas.PAC
