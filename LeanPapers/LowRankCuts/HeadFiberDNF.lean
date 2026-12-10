import LeanPapers.LowRankCuts.NativeUnmaskedApproximation

/-! Putting any original bounded-read comparator into actual head and tail coordinates. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [Fintype N]

def headTailLayout (head : Finset (Fin n)) : ↥head ⊕ Fin (n-head.card) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) ((finCongr (by simp)).symm.trans
    (Fintype.equivFin {i : Fin n // i ∉ head}).symm)).trans (Equiv.sumCompl (· ∈ head))

@[simp] theorem headTailLayout_inl (head : Finset (Fin n)) (i : ↥head) :
    headTailLayout head (.inl i) = i.val := rfl

theorem headTailLayout_inr_notMem (head : Finset (Fin n)) (i : Fin (n-head.card)) :
    headTailLayout head (.inr i) ∉ head := by
  change ((Fintype.equivFin {j : Fin n // j ∉ head}).symm _).val ∉ head
  exact ((Fintype.equivFin {j : Fin n // j ∉ head}).symm _).property

def headTailPullback (head : Finset (Fin n)) (f : Cube (Fin n) → ℝ) :
    Cube (↥head ⊕ Fin (n-head.card)) → ℝ :=
  fun z => f (z ∘ (headTailLayout head).symm)

def tailConjunction (head : Finset (Fin n)) (c : Conjunction (Fin n)) :
    Conjunction (Fin (n-head.card)) where
  support := Finset.univ.filter (fun i => headTailLayout head (.inr i) ∈ c.support)
  value := fun i => c.value (headTailLayout head (.inr i))

def headLiteralsAgree (head : Finset (Fin n)) (c : Conjunction (Fin n)) (h : Cube ↥head) : Prop :=
  ∀ i : ↥head, i.val ∈ c.support → h i = c.value i.val

def activeHeadTerms (head : Finset (Fin n)) (C : N → Conjunction (Fin n)) (h : Cube ↥head) : Finset N :=
  Finset.univ.filter (fun i => headLiteralsAgree head (C i) h)

theorem headTail_holds (head : Finset (Fin n)) (c : Conjunction (Fin n))
    (h : Cube ↥head) (x : Cube (Fin (n-head.card))) :
    c.holds (sumCube h x ∘ (headTailLayout head).symm) ↔
      headLiteralsAgree head c h ∧ (tailConjunction head c).holds x := by
  have hvalue (i : ↥head ⊕ Fin (n-head.card)) :
      (sumCube h x ∘ (headTailLayout head).symm) (headTailLayout head i) = sumCube h x i := by
    simp
  constructor
  · intro hw
    constructor
    · intro i hi
      have hz := hw (headTailLayout head (.inl i)) hi
      rw [hvalue] at hz
      exact hz
    · intro i hi
      have hz := hw (headTailLayout head (.inr i)) (Finset.mem_filter.mp hi).2
      rw [hvalue] at hz
      exact hz
  · rintro ⟨hh,hx⟩ i hi
    obtain ⟨j,rfl⟩ := (headTailLayout head).surjective i
    rw [hvalue]
    cases j with
    | inl j => exact hh j hi
    | inr j => exact hx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem headTail_dnfSign (head : Finset (Fin n)) (C : N → Conjunction (Fin n))
    (h : Cube ↥head) (x : Cube (Fin (n-head.card))) :
    headTailPullback head (dnfSign Finset.univ (fun i => (C i).holds)) (sumCube h x) =
      dnfSign (activeHeadTerms head C h) (fun i => (tailConjunction head (C i)).holds) x := by
  classical
  simp only [headTailPullback, dnfSign, headTail_holds, activeHeadTerms, Finset.mem_filter, Finset.mem_univ, true_and]

theorem tailConjunction_read (head : Finset (Fin n)) (C : N → Conjunction (Fin n))
    {r : ℕ} (hread : readOutside Finset.univ C head r) (v : Fin (n-head.card)) :
    (Finset.univ.filter (fun i => v ∈ (tailConjunction head (C i)).support)).card ≤ r := by
  have h := hread (headTailLayout head (.inr v)) (headTailLayout_inr_notMem head v)
  convert h using 1
  congr 1
  ext i
  simp [tailConjunction]

/-- The original full-cube correlation is the uniform mean of the actual
conditional correlations. The unknown head is only a proof parameter. -/
theorem correlation_headTail (head : Finset (Fin n)) (f g : Cube (Fin n) → ℝ) :
    correlation f g = average (fun h : Cube ↥head =>
      correlation (fun x => headTailPullback head f (sumCube h x))
        (fun x => headTailPullback head g (sumCube h x))) := by
  let e := joinCubeEquiv (headTailLayout head)
  unfold correlation
  rw [← average_equiv e, average_prod]
  rfl

end
end LeanPapers.LowRankCuts
