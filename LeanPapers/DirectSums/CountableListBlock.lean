import LeanPapers.DirectSums.FreeCompletion
import LeanPapers.DirectSums.ShatteredLists
import Mathlib.Data.Set.Countable

/-! A countable substitute for the free-label block in Appendix C. -/

namespace LeanPapers.DirectSums.Lists

private def prefixWord {a : ℕ} (default : Fin a) (w : Σ n : ℕ, Fin n → Fin a)
    (x : ℕ) : Option (Fin a) :=
  some (if hx : x < w.1 then w.2 ⟨x,hx⟩ else default)

/-- These total functions agree with a fixed label after a finite prefix. -/
def finitePrefixAlphabet {a : ℕ} (default : Fin a) : PartialClass ℕ (Fin a) :=
  Set.range (prefixWord default)

theorem finitePrefixAlphabet_countable {a : ℕ} (default : Fin a) :
    (finitePrefixAlphabet default).Countable :=
  Set.countable_range _

theorem finitePrefixCompletionLabel_countable {a : ℕ} (default : Fin a) :
    Countable (CompletionLabel (finitePrefixAlphabet default)) := by
  letI := (finitePrefixAlphabet_countable default).to_subtype
  infer_instance

/-- The repair retains all prescribed patterns on every finite support. -/
theorem finitePrefixAlphabet_extends {a : ℕ} (default : Fin a)
    (S : Finset ℕ) (g : ℕ → Fin a) :
    ∃ f ∈ finitePrefixAlphabet default, ∀ x ∈ S, f x = some (g x) := by
  let n := S.sup id + 1
  let w : Σ n : ℕ, Fin n → Fin a := ⟨n,fun i => g i.val⟩
  refine ⟨prefixWord default w,⟨w,rfl⟩,?_⟩
  intro x hx
  have hxn : x < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  simp [prefixWord,w,hxn]

theorem finitePrefixAlphabet_shatters {a : ℕ} (default : Fin a) (n : ℕ) :
    CartesianShatters (finitePrefixAlphabet default) a n := by
  refine ⟨⟨Fin.val,Fin.val_injective⟩,fun _ => Function.Embedding.refl _,?_⟩
  intro w
  let v : Σ n : ℕ, Fin n → Fin a := ⟨n,w⟩
  refine ⟨prefixWord default v,⟨v,rfl⟩,?_⟩
  intro i
  change prefixWord default v i.val = some (w i)
  simp [prefixWord,v,i.isLt]

theorem finitePrefixAlphabet_exact {a : ℕ} (default : Fin a) :
    ExactPolynomialCover (finitePrefixAlphabet default) a ∧
      ExactCompression (finitePrefixAlphabet default) a :=
  exactWidths_of_cartesianShatters (Nat.zero_lt_of_lt default.isLt)
    (Fintype.card_fin a) (finitePrefixAlphabet_shatters default)

end LeanPapers.DirectSums.Lists
