import LeanPapers.LowRankCuts.Basic

/-!
# Bounded-read DNF

The comparator class of Theorems 1.2 and B.1 and the width-trimming step of
Lemma B.3. Term indices preserve repeated terms when measuring read counts.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

structure Conjunction (I : Type*) where
  support : Finset I
  value : I → Bool

def Conjunction.holds {I : Type*} (c : Conjunction I) (z : Cube I) : Prop :=
  ∀ i ∈ c.support, z i = c.value i

def indicator {Ω : Type*} (P : Ω → Prop) (z : Ω) : ℝ := by
  classical
  exact if P z then 1 else 0

def dnfSign {Ω T : Type*} (terms : Finset T) (holds : T → Ω → Prop) (z : Ω) : ℝ := by
  classical
  exact if ∃ t ∈ terms, holds t z then 1 else -1

def readOutside {I T : Type*} (terms : Finset T) (conj : T → Conjunction I)
    (head : Finset I) (r : ℕ) : Prop := by
  classical
  exact ∀ i ∉ head, (terms.filter fun t => i ∈ (conj t).support).card ≤ r

def boundedReadClass (n s r k : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {c | ∃ m ≤ s, ∃ (terms : Fin m → Conjunction (Fin n)) (head : Finset (Fin n)),
    head.card ≤ k ∧ readOutside Finset.univ terms head r ∧
    c = dnfSign Finset.univ (fun t => (terms t).holds)}

def fiberInput {I : Type*} [DecidableEq I] (head : Finset I) (fixed free : Cube I) :
    Cube I := fun i => if i ∈ head then fixed i else free i

def Conjunction.headCompatible {I : Type*} (c : Conjunction I) (head : Finset I)
    (fixed : Cube I) : Prop := ∀ i ∈ c.support, i ∈ head → fixed i = c.value i

def Conjunction.remaining {I : Type*} [DecidableEq I] (c : Conjunction I)
    (head : Finset I) : Conjunction I :=
  ⟨c.support \ head, c.value⟩

theorem Conjunction.holds_fiberInput {I : Type*} [DecidableEq I] (c : Conjunction I)
    (head : Finset I) (fixed free : Cube I) :
    c.holds (fiberInput head fixed free) ↔
      c.headCompatible head fixed ∧ (c.remaining head).holds free := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hh
      simpa [fiberInput, hh] using h i hi
    · intro i hi
      obtain ⟨hs, hh⟩ := Finset.mem_sdiff.mp hi
      simpa [fiberInput, hh, remaining] using h i hs
  · rintro ⟨hc, hr⟩ i hi
    by_cases hh : i ∈ head
    · simpa [fiberInput, hh] using hc i hi hh
    · simpa [fiberInput, hh, remaining] using hr i (Finset.mem_sdiff.mpr ⟨hi, hh⟩)

/-- Conditioning removes incompatible terms and deletes the fixed literals. -/
theorem dnf_on_fiber {I T : Type*} [DecidableEq I] (terms : Finset T)
    (conj : T → Conjunction I) (head : Finset I) (fixed free : Cube I) :
    dnfSign terms (fun t => (conj t).holds) (fiberInput head fixed free) =
      dnfSign (by classical exact terms.filter fun t => (conj t).headCompatible head fixed)
        (fun t => ((conj t).remaining head).holds) free := by
  classical
  simp only [dnfSign, Finset.mem_filter, Conjunction.holds_fiberInput]
  congr 1
  apply propext
  aesop

theorem readOutside_conditioned {I T : Type*} [DecidableEq I] {terms : Finset T}
    {conj : T → Conjunction I} {head : Finset I} {r : ℕ} (fixed : Cube I)
    (h : readOutside terms conj head r) :
    readOutside (by classical exact terms.filter fun t => (conj t).headCompatible head fixed)
      (fun t => (conj t).remaining head) ∅ r := by
  classical
  intro i _
  by_cases hi : i ∈ head
  · simp [Conjunction.remaining, hi]
  · apply le_trans _ (h i hi)
    apply Finset.card_le_card
    intro t ht
    simp only [Conjunction.remaining, Finset.mem_filter, Finset.mem_sdiff] at ht ⊢
    exact ⟨ht.1.1, ht.2.1⟩

theorem conjunction_mass {I : Type*} [Fintype I] [DecidableEq I] (c : Conjunction I) :
    average (indicator c.holds) = ((2 : ℝ) ^ c.support.card)⁻¹ := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ c.support) (fun _ => Bool)
  let assignment : Cube {i // i ∈ c.support} := fun i => c.value i
  have hiff (z : Cube I) : c.holds z ↔ (e z).1 = assignment := by
    constructor
    · intro h
      funext i
      exact h i i.property
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  rw [← average_equiv e.symm (indicator c.holds), average_prod]
  have h : (fun x => average (fun y => indicator c.holds (e.symm (x, y)))) =
      fun x => if x = assignment then (1 : ℝ) else 0 := by
    funext x
    simp only [indicator, hiff, e.apply_symm_apply]
    exact average_const _
  rw [h]
  simp [average]

private theorem indicator_nonneg {Ω : Type*} (P : Ω → Prop) (z : Ω) :
    0 ≤ indicator P z := by
  classical
  unfold indicator
  split_ifs <;> norm_num

/-- The signed comparator changes only when at least one discarded term is true. -/
theorem dnf_trim_l2Sq_le {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (terms keep : Finset T) (hkeep : keep ⊆ terms) (holds : T → Ω → Prop) :
    l2Sq (fun z => dnfSign terms holds z - dnfSign keep holds z) ≤
      4 * ∑ t ∈ terms \ keep, average (indicator (holds t)) := by
  classical
  have hsum :
      average (fun z => ∑ t ∈ terms \ keep, indicator (holds t) z) =
        ∑ t ∈ terms \ keep, average (indicator (holds t)) := by
    unfold average
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [← hsum, ← average_const_mul]
  apply average_mono
  intro z
  have hnonneg : 0 ≤ 4 * ∑ t ∈ terms \ keep, indicator (holds t) z :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => indicator_nonneg (holds t) z)
  unfold dnfSign
  by_cases hk : ∃ t ∈ keep, holds t z
  · obtain ⟨t, ht, ht'⟩ := hk
    have ha : ∃ t ∈ terms, holds t z := ⟨t, hkeep ht, ht'⟩
    have hk' : ∃ t ∈ keep, holds t z := ⟨t, ht, ht'⟩
    simpa [ha, hk'] using hnonneg
  · by_cases ha : ∃ t ∈ terms, holds t z
    · obtain ⟨t, ht, ht'⟩ := ha
      have ha' : ∃ t ∈ terms, holds t z := ⟨t, ht, ht'⟩
      have hm : t ∈ terms \ keep :=
        Finset.mem_sdiff.mpr ⟨ht, fun ht'' => hk ⟨t, ht'', ht'⟩⟩
      have hbound := Finset.single_le_sum
        (f := fun t => indicator (holds t) z)
        (fun t _ => indicator_nonneg (holds t) z) hm
      have hone : indicator (holds t) z = 1 := by simp [indicator, ht']
      change indicator (holds t) z ≤ _ at hbound
      rw [hone] at hbound
      norm_num [ha', hk]
      linarith
    · simpa [ha, hk] using hnonneg

theorem width_trimming {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
    (terms : Finset T) (conj : T → Conjunction I) (w : ℕ) :
    l2Sq (fun z => dnfSign terms (fun t => (conj t).holds) z -
      dnfSign (terms.filter fun t => (conj t).support.card ≤ w)
        (fun t => (conj t).holds) z) ≤
      4 * (terms.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ := by
  let keep := terms.filter fun t => (conj t).support.card ≤ w
  have hkeep : keep ⊆ terms := Finset.filter_subset _ _
  have hm := dnf_trim_l2Sq_le terms keep hkeep (fun t => (conj t).holds)
  have hsum : (∑ t ∈ terms \ keep, average (indicator (conj t).holds)) ≤
      terms.card * ((2 : ℝ) ^ w)⁻¹ := by
    calc
      _ ≤ ∑ _t ∈ terms \ keep, ((2 : ℝ) ^ w)⁻¹ := by
        apply Finset.sum_le_sum
        intro t ht
        have hw : w ≤ (conj t).support.card := by
          obtain ⟨ht, hnot⟩ := Finset.mem_sdiff.mp ht
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨ht, by omega⟩)
        rw [conjunction_mass]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hw)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hh : ((terms \ keep).card : ℝ) ≤ (terms.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (show terms \ keep ⊆ terms from Finset.sdiff_subset)
        exact mul_le_mul_of_nonneg_right hh (by positivity)
  calc
    _ ≤ 4 * ∑ t ∈ terms \ keep, average (indicator (conj t).holds) := hm
    _ ≤ _ := by linarith

theorem width_trimming_at_budget {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
    (terms : Finset T) (conj : T → Conjunction I) (w : ℕ) {γ : ℝ}
    (hbudget : (terms.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ ≤ γ ^ 12) :
    l2Norm (fun z => dnfSign terms (fun t => (conj t).holds) z -
      dnfSign (terms.filter fun t => (conj t).support.card ≤ w)
        (fun t => (conj t).holds) z) ≤ 2 * γ ^ 6 := by
  unfold l2Norm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hm := width_trimming terms conj w
  linarith

theorem short_term_count {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
    (terms : Finset T) (conj : T → Conjunction I) (w : ℕ) :
    ((terms.filter fun t => (conj t).support.card < w).card : ℝ) ≤
      (∑ t ∈ terms, average (indicator (conj t).holds)) * (2 : ℝ) ^ w := by
  let short := terms.filter fun t => (conj t).support.card < w
  have hp : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  apply (div_le_iff₀ hp).mp
  change (short.card : ℝ) / (2 : ℝ) ^ w ≤ _
  calc
    _ = ∑ _t ∈ short, ((2 : ℝ) ^ w)⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ t ∈ short, average (indicator (conj t).holds) := by
      apply Finset.sum_le_sum
      intro t ht
      have hw : (conj t).support.card ≤ w := (Finset.mem_filter.mp ht).2.le
      rw [conjunction_mass]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hw)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => average_nonneg (indicator_nonneg (conj t).holds))

end

end LeanPapers.LowRankCuts
