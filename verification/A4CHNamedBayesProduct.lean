import A4CHNamedBayesTensor
import A4CHAtomicIIDBayes

/-! The Boolean-valued iid observation and label names induce the exact
product pattern, without atomicity of the input or the probability law. -/

open Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem tuple_eq_of_entry_eq {Γ : B} (r : ℕ) (a b : Fin r → bSet B)
    (h : ∀ i, Γ ≤ a i =ᴮ b i) : Γ ≤ atomicTupleName r a =ᴮ atomicTupleName r b := by
  induction r with
  | zero => exact bSet.bv_refl
  | succ r ih => exact bSet.pair_congr (h 0) (ih _ _ (fun i => h i.succ))

private theorem tuple_eq_implies_entry_eq (r : ℕ) (a b : Fin r → bSet B) (j : Fin r) :
    (atomicTupleName r a =ᴮ atomicTupleName r b) ≤ (a j =ᴮ b j) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    have h := bSet.pair_eq_pair_iff.mp (show (atomicTupleName (r+1) a =ᴮ atomicTupleName (r+1) b) ≤
      bSet.pair (a 0) (atomicTupleName r (a ∘ Fin.succ)) =ᴮ
        bSet.pair (b 0) (atomicTupleName r (b ∘ Fin.succ)) from le_rfl)
    induction j using Fin.cases with
    | zero => exact h.1
    | succ j => exact h.2.trans (ih _ _ j)

private theorem tupleEquality_test {Γ : B} (r : ℕ) (a b : Fin r → bSet B) (bit : Fin r → Bool)
    (h : ∀ i, Γ ≤ if bit i then (a i =ᴮ b i) else (a i =ᴮ b i)ᶜ) :
    Γ ≤ if (∀ i, bit i = true) then (atomicTupleName r a =ᴮ atomicTupleName r b)
      else (atomicTupleName r a =ᴮ atomicTupleName r b)ᶜ := by
  by_cases hb : ∀ i, bit i = true
  · rw [if_pos hb]
    exact tuple_eq_of_entry_eq r a b (fun i => by simpa only [hb i,if_true] using h i)
  · rw [if_neg hb]
    obtain ⟨i,hi⟩ := not_forall.mp hb
    exact (show Γ ≤ (a i =ᴮ b i)ᶜ from by simpa only [if_neg hi] using h i).trans
      (compl_le_compl (tuple_eq_implies_entry_eq r a b i))

variable {Θ : Type} [Fintype Θ]

omit [Fintype Θ] in
set_option maxHeartbeats 1600000 in
/-- Exact membership in the joint equality cell, using actual component
and tuple graph lookups. The input name may itself be a training/test
reindexing of the component inputs. -/
theorem namedBayesPattern_iid_mem {Γ : B} (r : ℕ) (baseZ baseObs baseLab : Fin r → bSet B)
    (t a y : Fin r → Θ → bSet B) (z : Fin r → bSet B) (p : Fin r → BayesPattern Θ)
    (hBase : ∀ i, Γ ≤ z i ∈ᴮ namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p i))
    (ho : ∀ i, Γ ≤ bSet.is_func (baseObs i)) (hl : ∀ i, Γ ≤ bSet.is_func (baseLab i))
    (hO : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (z i)) (a i θ) ∈ᴮ baseObs i)
    (hL : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (z i)) (y i θ) ∈ᴮ baseLab i)
    (Z obs lab z' : bSet B)
    (hZ : Γ ≤ z' ∈ᴮ Z)
    (ho' : Γ ≤ bSet.is_func obs) (hl' : Γ ≤ bSet.is_func lab)
    (hO' : ∀ θ : Fin r → Θ,
      Γ ≤ bSet.pair (bSet.pair (atomicTupleName r (fun i => t i (θ i))) z')
        (atomicTupleName r (fun i => a i (θ i))) ∈ᴮ obs)
    (hL' : ∀ θ : Fin r → Θ,
      Γ ≤ bSet.pair (bSet.pair (atomicTupleName r (fun i => t i (θ i))) z')
        (atomicTupleName r (fun i => y i (θ i))) ∈ᴮ lab) :
    Γ ≤ z' ∈ᴮ namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t i (θ i)))
      (iidBayesPattern r p) := by
  let T (θ : Fin r → Θ) := atomicTupleName r (fun i => t i (θ i))
  let E (q : Bool × (Fin r → Θ) × (Fin r → Θ)) :=
    graphAgreementEvent Z (if q.1 then obs else lab) (T q.2.1) (T q.2.2)
  let bits (q : Bool × (Fin r → Θ) × (Fin r → Θ)) :=
    if q.1 then (iidBayesPattern r p).1 q.2.1 q.2.2 else (iidBayesPattern r p).2 q.2.1 q.2.2
  change Γ ≤ z' ∈ᴮ namedFiniteBooleanCell Z E bits
  rw [namedFiniteBooleanCell_mem]
  apply le_inf hZ
  apply le_iInf
  rintro ⟨b,θ,θ'⟩
  have hc (i : Fin r) := namedBayesPattern_lookup_bits (baseZ i) (baseObs i) (baseLab i) (t i) (p i)
    (z i) (a i) (y i) (hBase i) (ho i) (hl i) (hO i) (hL i)
  have finish (g : bSet B) (u v : bSet B) (Q : Prop) [Decidable Q]
      (hf : Γ ≤ bSet.is_func g)
      (hu : Γ ≤ bSet.pair (bSet.pair (T θ) z') u ∈ᴮ g)
      (hv : Γ ≤ bSet.pair (bSet.pair (T θ') z') v ∈ᴮ g)
      (he : Γ ≤ if Q then (u =ᴮ v) else (u =ᴮ v)ᶜ) :
      Γ ≤ if Q then (z' ∈ᴮ graphAgreementEvent Z g (T θ) (T θ'))
        else (z' ∈ᴮ graphAgreementEvent Z g (T θ) (T θ'))ᶜ := by
    have hEq : Γ ⊓ (z' ∈ᴮ graphAgreementEvent Z g (T θ) (T θ')) = Γ ⊓ (u =ᴮ v) := by
      rw [graphAgreementEvent_mem,← inf_assoc,inf_of_le_left hZ,graphAgreementValue_lookup_eq g _ _ _ _ _ hf hu hv]
    by_cases h : Q
    · rw [if_pos h] at he ⊢
      exact ((le_inf le_rfl he).trans_eq hEq.symm).trans inf_le_right
    · rw [if_neg h] at he ⊢
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      rw [hEq]
      exact (le_inf inf_le_right (inf_le_left.trans he)).trans inf_compl_eq_bot.le
  cases b
  · change Γ ≤ if decide (∀ i, (p i).2 (θ i) (θ' i) = true) then (z' ∈ᴮ graphAgreementEvent Z lab (T θ) (T θ'))
      else (z' ∈ᴮ graphAgreementEvent Z lab (T θ) (T θ'))ᶜ
    simp only [decide_eq_true_eq]
    exact finish lab _ _ _ hl' (hL' θ) (hL' θ')
      (tupleEquality_test r _ _ (fun i => (p i).2 (θ i) (θ' i)) (fun i => (hc i).2 _ _))
  · change Γ ≤ if decide (∀ i, (p i).1 (θ i) (θ' i) = true) then (z' ∈ᴮ graphAgreementEvent Z obs (T θ) (T θ'))
      else (z' ∈ᴮ graphAgreementEvent Z obs (T θ) (T θ'))ᶜ
    simp only [decide_eq_true_eq]
    exact finish obs _ _ _ ho' (hO' θ) (hO' θ')
      (tupleEquality_test r _ _ (fun i => (p i).1 (θ i) (θ' i)) (fun i => (hc i).1 _ _))

#print axioms namedBayesPattern_iid_mem

end A4CH
