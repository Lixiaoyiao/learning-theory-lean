import Juntas.Blocks
import Juntas.CoefficientGrid
import Juntas.WalshBudget
import Mathlib.Data.Fintype.Pi

/-! Enumeration by length-d words, with duplicates. No oracle for
relevance, low-order spectrum, hidden grouping or the bias is used. -/
open Finset
namespace Juntas.Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d m : ℕ}

def signZ (a : Bool) : ℤ := if a then -1 else 1

def scoreZ (xs : Fin m → Cube ι) (y : Fin m → Bool) (S : Finset ι) :=
  ∑ j, signZ (y j) * ∏ i, if i ∈ S then signZ (xs j i) else 1

def marked (r : ℕ) (xs : Fin m → Cube ι) (y : Fin m → Bool) (S : Finset ι) : Bool :=
  decide ((m:ℤ) < 2*2^r*|scoreZ xs y S|)

def scan (d r : ℕ) (xs : Fin m → Cube ι) (y : Fin m → Bool) : Finset ι :=
  (univ : Finset (Fin d → ι)).biUnion fun v =>
    let S := univ.image v
    if marked r xs y S then S else ∅

omit [DecidableEq ι] in
theorem number (d : ℕ) :
    (univ : Finset (Fin d → ι)).card = (Fintype.card ι)^d := by
  simp

omit [Fintype ι] in
theorem codes {S : Finset ι} (hn : S.Nonempty) (h : S.card ≤ d) :
    ∃ v : Fin d → ι, univ.image v = S := by
  letI : Nonempty S := hn.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin d) by simpa)
  refine ⟨fun i => (Function.invFun e i).val,?_⟩
  ext i
  constructor
  · rintro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (Function.invFun e j).property
  intro hi
  refine mem_image.mpr ⟨e ⟨i,hi⟩,mem_univ _,?_⟩
  rw [Function.leftInverse_invFun e.injective _]

theorem scanned {r : ℕ} {xs : Fin m → Cube ι} {y : Fin m → Bool} {i : ι} :
    i ∈ scan d r xs y ↔ ∃ S : Finset ι, i ∈ S ∧ S.card ≤ d ∧ marked r xs y S := by
  simp only [scan,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨v,hv⟩
    split at hv
    · rename_i he
      exact ⟨_,hv,card_image_le.trans (by simp),he⟩
    simp at hv
  rintro ⟨S,hi,hs,hm⟩
  obtain ⟨v,hv⟩ := codes ⟨_,hi⟩ hs
  exact ⟨v,by rw [hv,if_pos hm]; exact hi⟩

theorem scoreZ_value (xs : Fin m → Cube ι) (f : Cube ι → Bool) (S : Finset ι) :
    (scoreZ xs (f ∘ xs) S : ℝ) = ∑ j, signBit (f (xs j)) * chi (mask S) (xs j) := by
  have he (a : Bool) : (signZ a : ℝ) = signBit a := by cases a <;> simp [signZ,signBit]
  simp only [scoreZ,Int.cast_sum,Int.cast_mul,Int.cast_prod,apply_ite (Int.cast (R := ℝ)),
    Int.cast_one,he,Function.comp_apply,chi,mask,decide_eq_true_eq]

theorem marked_iff {r : ℕ} (hm : 0 < m) (xs : Fin m → Cube ι)
    (f : Cube ι → Bool) (S : Finset ι) :
    marked r xs (f ∘ xs) S ↔ radius r <
      |empirical (fun x => signBit (f x) * chi (mask S) x) xs| := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [marked,decide_eq_true_eq,radius,empirical,abs_div,abs_of_pos hp,
    ← scoreZ_value,div_lt_div_iff₀ (by positivity) hp,one_mul,mul_comm (|_|)]
  norm_cast

end Juntas.Spectral
