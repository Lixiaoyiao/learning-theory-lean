import LeanPapers.LowRankCuts.ReadDNF

/-! Local certificate arguments in the lower-bound proof of Theorem C.1. -/

namespace LeanPapers.LowRankCuts

variable {I B T : Type*}

def switchBlock [DecidableEq B] (block : I → B) (x : Cube I) (b : B) : Cube I :=
  fun i => if block i = b then true else x i

theorem Conjunction.holds_of_two_switches [DecidableEq B] (c : Conjunction I)
    (block : I → B) (x : Cube I) {b b' : B} (hne : b ≠ b')
    (h : c.holds (switchBlock block x b)) (h' : c.holds (switchBlock block x b')) :
    c.holds x := by
  intro i hi
  by_cases hb : block i = b
  · have hb' : block i ≠ b' := fun hb' => hne (hb.symm.trans hb')
    simpa [switchBlock, hb'] using h' i hi
  · simpa [switchBlock, hb] using h i hi

/-- Each accepting switch at a fixed rejecting point requires a distinct term. -/
theorem count_terms_ge_accepting_switches [DecidableEq B] (block : I → B) (x : Cube I)
    (terms : Finset T) (conj : T → Conjunction I) (switches : Finset B)
    (hreject : ∀ t ∈ terms, ¬(conj t).holds x)
    (haccept : ∀ b ∈ switches, ∃ t ∈ terms, (conj t).holds (switchBlock block x b)) :
    switches.card ≤ terms.card := by
  classical
  let f : {b // b ∈ switches} → {t // t ∈ terms} := fun b =>
    ⟨(haccept b b.property).choose, (haccept b b.property).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hn
    have h₁ : (conj (f a).val).holds (switchBlock block x a.val) :=
      (haccept a a.property).choose_spec.2
    have h₂ : (conj (f a).val).holds (switchBlock block x b.val) := by
      rw [hab]
      exact (haccept b b.property).choose_spec.2
    exact hreject (f a).val (f a).property
      (Conjunction.holds_of_two_switches _ block x hn h₁ h₂)
  simpa using Fintype.card_le_of_injective f hf

theorem jointly_satisfiable_of_pairwise (terms : Finset T) (conj : T → Conjunction I)
    (h : ∀ t ∈ terms, ∀ u ∈ terms, t ≠ u →
      ∃ z, (conj t).holds z ∧ (conj u).holds z) :
    ∃ z, ∀ t ∈ terms, (conj t).holds z := by
  classical
  let z : Cube I := fun i =>
    if ht : ∃ t ∈ terms, i ∈ (conj t).support then (conj ht.choose).value i else false
  refine ⟨z, ?_⟩
  intro t ht i hi
  have hex : ∃ u ∈ terms, i ∈ (conj u).support := ⟨t, ht, hi⟩
  change (if ht : ∃ u ∈ terms, i ∈ (conj u).support then
    (conj ht.choose).value i else false) = _
  rw [dif_pos hex]
  by_cases htu : hex.choose = t
  · rw [htu]
  · obtain ⟨v, h₁, h₂⟩ := h hex.choose hex.choose_spec.1 t ht htu
    exact (h₁ i hex.choose_spec.2).symm.trans (h₂ i hi)

end LeanPapers.LowRankCuts
