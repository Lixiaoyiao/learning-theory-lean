import LeanPapers.DirectSums.Risk.DirectSum
import LeanPapers.DirectSums.Natarajan
import LeanPapers.DirectSums.DS
import Mathlib.Data.Nat.Find

/-! The dimension comparisons used in the sharp agnostic amplification bound. -/

open scoped BigOperators Classical

namespace LeanPapers.DirectSums

variable {X Y : Type*}

theorem NatarajanShatters.hasDim {H : Set (X → Y)} {m : ℕ} {x : Fin m → X}
    (h : NatarajanShatters H x) : DS.HasDim H 1 m := by
  classical
  have hx := h.injective
  obtain ⟨y,hy,hw⟩ := h
  let row (b : Fin m → Bool) (j : Fin m) := y j (b j)
  let rows := Finset.univ.image row
  have hrow (b : Fin m → Bool) : row b ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨⟨x,hx⟩,rows,⟨⟨row (fun _ => false),hrow _⟩,?_⟩,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    let bits (j : Fin 2) : Fin m → Bool := Function.update b i (j = 1)
    refine ⟨row ∘ bits,?_ ,?_⟩
    · intro j k e
      have he := congrFun e i
      fin_cases j <;> fin_cases k
      · rfl
      · exact False.elim (hy i (by simpa [row,bits] using he))
      · exact False.elim (hy i (by simpa [row,bits] using he.symm))
      · rfl
    · intro j
      exact ⟨hrow _,fun l hl => by simp [row,bits,Function.update_of_ne hl]⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,he⟩ := hw b
    exact ⟨f,hf,fun i => (he i).symm⟩

open private factor_slice_witness shatters_reindex from LeanPapers.DirectSums.Natarajan

/-- Assign each shattered product coordinate to one component on which its
two labels differ. Each component receives at most the marginal dimension. -/
theorem conceptPower_natarajanAtMost {H : Set (X → Y)} {r d m : ℕ}
    (hD : ∀ k (x : Fin k → X), NatarajanShatters H x → k ≤ d)
    {x : Fin m → Fin r → X} (h : NatarajanShatters (Risk.conceptPower H r) x) :
    m ≤ r*d := by
  classical
  have he : natProduct (fun _ : Fin r => H) = Risk.conceptPower H r := by
    ext f
    exact ⟨fun ⟨g,hg,he⟩ => ⟨g,hg,funext fun y => funext (he y)⟩,
      fun ⟨g,hg,he⟩ => ⟨g,hg,fun y j => congrFun (congrFun he y) j⟩⟩
  rw [← he] at h
  obtain ⟨y,hy,hw⟩ := h
  have hdiff (k : Fin m) : ∃ i, y k false i ≠ y k true i := by
    by_contra! hh
    exact hy k (funext hh)
  choose a ha using hdiff
  let J (i : Fin r) := {k : Fin m // a k = i}
  have hle (i : Fin r) : Fintype.card (J i) ≤ d := by
    have hx := (factor_slice_witness hw a i ha).1
    exact hD _ _ (shatters_reindex hx (Fintype.equivFin (J i)).symm)
  let e : Fin m ≃ Σ i, J i :=
    { toFun := fun k => ⟨a k,⟨k,rfl⟩⟩
      invFun := fun k => k.2.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨i,k,rfl⟩; rfl }
  have hm : m = ∑ i, Fintype.card (J i) := by
    simpa [Fintype.card_sigma] using Fintype.card_congr e
  rw [hm,← show (∑ _ : Fin r, d) = r*d by simp]
  exact Finset.sum_le_sum fun i _ => hle i

theorem exists_exact_natarajan_of_le {H : Set (X → Y)} {d : ℕ} (hH : H.Nonempty)
    (hD : ∀ k (x : Fin k → X), NatarajanShatters H x → k ≤ d) :
    ∃ v, v ≤ d ∧ HasNatarajanDim H v := by
  classical
  let W (m : ℕ) := ∃ x : Fin m → X, NatarajanShatters H x
  let v := Nat.findGreatest W d
  have h0 : W 0 := by
    obtain ⟨f,hf⟩ := hH
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => ⟨f,hf,fun i => Fin.elim0 i⟩⟩
  refine ⟨v,Nat.findGreatest_le _,Nat.findGreatest_spec (Nat.zero_le _) h0,?_⟩
  intro m x hx
  exact Nat.le_findGreatest (hD m x hx) (show W m from ⟨x,hx⟩)

theorem DS.exists_exact_of_atMost {H : Set (X → Y)} {q d : ℕ} (hH : H.Nonempty)
    (hD : DS.AtMost H q d) : ∃ k, k ≤ d ∧ DS.Exact H q k := by
  classical
  obtain ⟨f,hf⟩ := hH
  have h0 : DS.HasDim H q 0 :=
    ⟨⟨Fin.elim0,fun {i} => Fin.elim0 i⟩,{Fin.elim0},⟨by simp,fun _ _ i => Fin.elim0 i⟩,
      fun _ _ => ⟨f,hf,fun i => Fin.elim0 i⟩⟩
  refine ⟨Nat.findGreatest (DS.HasDim H q) d, Nat.findGreatest_le _,
    Nat.findGreatest_spec (Nat.zero_le _) h0,?_⟩
  intro m hm
  exact Nat.le_findGreatest (hD m hm) hm

end LeanPapers.DirectSums
