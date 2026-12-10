import A4CHAtomicProbability

/-! Exact finite independent products and the corresponding internal
rectangle probability identity. -/

open Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {F G : Type}

def atomPairs (x : F → bSet B) (y : G → bSet B) : F × G → bSet B :=
  fun p => bSet.pair (x p.1) (y p.2)

def productWeights (u : F → ℝ) (v : G → ℝ) : F × G → ℝ :=
  fun p => u p.1 * v p.2

def rectangleMask (a : F → Bool) (b : G → Bool) : F × G → Bool :=
  fun p => a p.1 && b p.2

private theorem productAtomicSet_membership (x : F → bSet B) (y : G → bSet B)
    (a : F → Bool) (b : G → Bool) (z : bSet B) :
    (z ∈ᴮ bSet.prod (atomicSubset x a) (atomicSubset y b)) =
      ⨆ p : {i : F // a i = true} × {j : G // b j = true}, (z =ᴮ bSet.pair (x p.1.val) (y p.2.val)) := by
  rw [bSet.mem_unfold]
  change (⨆ p : {i : F // a i = true} × {j : G // b j = true}, ((⊤ : B) ⊓ ⊤) ⊓
    (z =ᴮ bSet.pair (x p.1.val) (y p.2.val))) = _
  simp only [top_inf_eq]

theorem atomicSubset_rectangle (x : F → bSet B) (y : G → bSet B) (a : F → Bool) (b : G → Bool) :
    (⊤ : B) ≤ atomicSubset (atomPairs x y) (rectangleMask a b) =ᴮ
      bSet.prod (atomicSubset x a) (atomicSubset y b) := by
  have h (z : bSet B) : (z ∈ᴮ atomicSubset (atomPairs x y) (rectangleMask a b)) =
      (z ∈ᴮ bSet.prod (atomicSubset x a) (atomicSubset y b)) := by
    rw [atomicSubset_mem,productAtomicSet_membership]
    apply le_antisymm
    · apply iSup_le
      intro p
      have hp := Bool.and_eq_true_iff.mp p.property
      exact le_iSup_of_le (⟨p.val.1,hp.1⟩,⟨p.val.2,hp.2⟩) le_rfl
    · apply iSup_le
      intro p
      exact le_iSup_of_le
        (⟨(p.1.val,p.2.val),Bool.and_eq_true_iff.mpr ⟨p.1.property,p.2.property⟩⟩ :
          {p : F × G // rectangleMask a b p = true}) le_rfl
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,top_inf_eq]
    exact (h z).le
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,top_inf_eq]
    exact (h z).ge

variable [Fintype F] [Fintype G]

theorem atomicMass_rectangle (u : F → ℝ) (v : G → ℝ) (a : F → Bool) (b : G → Bool) :
    atomicMass (productWeights u v) (rectangleMask a b) = atomicMass u a * atomicMass v b := by
  unfold atomicMass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases hi : a i <;> cases hj : b j <;> simp [rectangleMask,productWeights,hi,hj]

/-- The actual independent product law assigns the product of the
two marginal masses to every representable internal rectangle. -/
theorem atomicProbabilityGraph_rectangle (x : F → bSet B) (y : G → bSet B) (u : F → ℝ) (v : G → ℝ)
    (a : F → Bool) (b : G → Bool) :
    (⊤ : B) ≤ bSet.pair (bSet.prod (atomicSubset x a) (atomicSubset y b))
      (groundRealCut B (atomicMass u a * atomicMass v b)) ∈ᴮ atomicProbabilityGraph (atomPairs x y) (productWeights u v) := by
  rw [← atomicMass_rectangle]
  exact bSet.mem_congr (bSet.pair_congr (atomicSubset_rectangle x y a b) bSet.bv_refl) bSet.bv_refl
    (atomicProbabilityGraph_mem_mask _ _ _)

omit [Fintype F] [Fintype G] in
theorem atomPairs_separated (x : F → bSet B) (y : G → bSet B)
    (hX : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥)
    (hY : ∀ i j, i ≠ j → (y i =ᴮ y j) = ⊥) :
    ∀ i j, i ≠ j → (atomPairs x y i =ᴮ atomPairs x y j) = ⊥ := by
  intro i j hij
  apply le_antisymm _ bot_le
  have hp := bSet.pair_eq_pair_iff.mp (le_rfl :
    (atomPairs x y i =ᴮ atomPairs x y j) ≤ bSet.pair (x i.1) (y i.2) =ᴮ bSet.pair (x j.1) (y j.2))
  by_cases h : i.1 = j.1
  · exact hp.2.trans_eq (hY i.2 j.2 (fun k => hij (Prod.ext h k)))
  · exact hp.1.trans_eq (hX i.1 j.1 h)

theorem productWeights_sum (u : F → ℝ) (v : G → ℝ) :
    (∑ p, productWeights u v p) = (∑ i, u i) * (∑ j, v j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl

#print axioms atomicProbabilityGraph_rectangle
#print axioms atomPairs_separated
#print axioms productWeights_sum

end A4CH
