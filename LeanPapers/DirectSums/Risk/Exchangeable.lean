import LeanPapers.DirectSums.Risk.Insertion
import Mathlib.Data.Fintype.Perm

/-! Permutation classes of a finite reserve sample for deterministic simulation. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Z : Type*} {k : ℕ}

def ConstantSample (s : Fin k → Z) : Prop := ∀ i j, s i = s j

/-- All distinct orderings of the same observed reserve sample. -/
def sampleOrbit (s : Fin k → Z) : Finset (Fin k → Z) := by
  classical
  exact Finset.univ.image (fun e : Equiv.Perm (Fin k) => s ∘ e)

theorem mem_sampleOrbit_self (s : Fin k → Z) : s ∈ sampleOrbit s := by
  classical
  exact Finset.mem_image.mpr ⟨Equiv.refl (Fin k), Finset.mem_univ _, rfl⟩

theorem sampleOrbit_eq_of_mem {s t : Fin k → Z} (ht : t ∈ sampleOrbit s) : sampleOrbit t = sampleOrbit s := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  ext u
  constructor
  · rintro hu
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨f.trans e, Finset.mem_univ _, rfl⟩
  · rintro hu
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨f.trans e.symm, Finset.mem_univ _, ?_⟩
    funext i
    simp [Function.comp_def]

theorem constantSample_of_mem_sampleOrbit {s t : Fin k → Z} (h : ConstantSample s)
    (ht : t ∈ sampleOrbit s) : t = s := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  exact funext fun i => h _ _

theorem iid_mass_eq_of_mem_sampleOrbit [Fintype Z] (p : Law Z) {s t : Fin k → Z}
    (ht : t ∈ sampleOrbit s) :
    (Law.pi (fun _ : Fin k => p)).mass t = (Law.pi (fun _ : Fin k => p)).mass s := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
  exact Equiv.prod_comp e (fun i => p.mass (s i))

private theorem swapped_ne_iff (s : Fin k → Z) (a b : Fin k) (hne : s a ≠ s b) (j : Fin k) :
    s (Equiv.swap a b j) ≠ s j ↔ j = a ∨ j = b := by
  by_cases hja : j = a
  · subst j
    simp [hne.symm]
  · by_cases hjb : j = b
    · subst j
      simp [hne]
    · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, hja, hjb]

/-- Every nonconstant length-`k` reserve sample has at least `k` distinct orderings.
Use the identity and swaps between two labels, omitting their shared swap once. -/
theorem card_sampleOrbit_ge_of_nonconstant (s : Fin k → Z) (hn : ¬ ConstantSample s) :
    k ≤ (sampleOrbit s).card := by
  classical
  unfold ConstantSample at hn
  push Not at hn
  obtain ⟨a, b, hab⟩ := hn
  have hab' : a ≠ b := fun h => hab (congrArg s h)
  let reorder (i : Fin k) : Fin k → Z :=
    if i = a then s else if s i = s a then s ∘ Equiv.swap b i else s ∘ Equiv.swap a i
  have hreorder (i : Fin k) : reorder i ∈ sampleOrbit s := by
    unfold reorder
    split
    · exact mem_sampleOrbit_self s
    · split
      · exact Finset.mem_image.mpr ⟨Equiv.swap b i, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨Equiv.swap a i, Finset.mem_univ _, rfl⟩
  have hchange (i : Fin k) (hi : i ≠ a) (j : Fin k) : reorder i j ≠ s j ↔
      j = (if s i = s a then b else a) ∨ j = i := by
    by_cases hi' : s i = s a
    · simp only [reorder, hi, hi', if_false, if_true, Function.comp_apply]
      exact swapped_ne_iff s b i (fun h => hab (hi'.symm.trans h.symm)) j
    · simp only [reorder, hi, hi', if_false, Function.comp_apply]
      exact swapped_ne_iff s a i (Ne.symm hi') j
  have hinj : Function.Injective reorder := by
    intro i j hij
    by_cases hi : i = a
    · by_contra! hne
      have hj : j ≠ a := fun h => hne (hi.trans h.symm)
      have hbad := (hchange j hj j).mpr (Or.inr rfl)
      apply hbad
      rw [← hij]
      simp [reorder, hi]
    · have hj : j ≠ a := by
        intro hj
        have hbad := (hchange i hi i).mpr (Or.inr rfl)
        apply hbad
        rw [hij]
        simp [reorder, hj]
      have hsame (x : Fin k) :
          (x = (if s i = s a then b else a) ∨ x = i) ↔
          (x = (if s j = s a then b else a) ∨ x = j) := by
        rw [← hchange _ hi, ← hchange _ hj, hij]
      by_cases hi' : s i = s a <;> by_cases hj' : s j = s a
      · have ht := (hsame i).mp (Or.inr rfl)
        simp only [hj', if_true] at ht
        exact ht.resolve_left (fun h => hab (hi'.symm.trans (congrArg s h)))
      · have ht := (hsame a).mpr (by simp [hj'])
        simp [hi', hab', Ne.symm hi] at ht
      · have ht := (hsame a).mp (by simp [hi'])
        simp [hj', hab', hj.symm] at ht
      · have ht := (hsame i).mp (Or.inr rfl)
        simp [hj', hi] at ht
        exact ht
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k))) reorder
    (fun i _ => hreorder i) hinj.injOn
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Comparisons under the uniform law on each orbit carry over to the iid reserve law. -/
theorem expect_iid_le_of_orbit_sums [Fintype Z] (p : Law Z) (f g : (Fin k → Z) → ℝ)
    (hfg : ∀ s, (∑ t ∈ sampleOrbit s, f t) ≤ ∑ t ∈ sampleOrbit s, g t) :
    (Law.pi (fun _ : Fin k => p)).expect f ≤ (Law.pi (fun _ : Fin k => p)).expect g := by
  classical
  let Q := Law.pi (fun _ : Fin k => p)
  let T := (Finset.univ : Finset (Fin k → Z)).image sampleOrbit
  have hmember (t : Fin k → Z) (_ : t ∈ Finset.univ) : sampleOrbit t ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  change (∑ t, Q.mass t * f t) ≤ ∑ t, Q.mass t * g t
  rw [← Finset.sum_fiberwise_of_maps_to hmember (fun t => Q.mass t * f t),
    ← Finset.sum_fiberwise_of_maps_to hmember (fun t => Q.mass t * g t)]
  apply Finset.sum_le_sum
  intro O hO
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hO
  have hfibre : (Finset.univ.filter (fun t => sampleOrbit t = sampleOrbit s)) = sampleOrbit s := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← h]
      exact mem_sampleOrbit_self t
    · exact sampleOrbit_eq_of_mem
  rw [hfibre]
  have he (a : (Fin k → Z) → ℝ) : (∑ t ∈ sampleOrbit s, Q.mass t * a t) =
      Q.mass s * (∑ t ∈ sampleOrbit s, a t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [show Q.mass t = Q.mass s from iid_mass_eq_of_mem_sampleOrbit p ht]
  rw [he f, he g]
  exact mul_le_mul_of_nonneg_left (hfg s) (Q.mass_nonneg s)

end LeanPapers.DirectSums.Risk

