import Juntas.SparseRows
import Juntas.Padding
import Juntas.Layout
import Juntas.Tapes

/-! Finite forms of the sparse-parity reductions of Theorems 4 and 7.
The test reads ordinary rows, and the secret is universally quantified
after choosing the test. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def EqualBlocks {α : Type} [DecidableEq α] (F : Family α) (r : ℕ) : Prop :=
  Valid F ∧ F.card % 2 = 1 ∧ (positions F).card ≤ r ∧ ∃ l, ∀ B ∈ F, B.card = l

variable {J α κ H Ω : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype H] [Fintype Ω] {η : ℝ}
  (h₀ : 0 ≤ η) (h₁ : η ≤ 1) {b k r m v : ℕ}
  (e : Layout (Fin b) J κ α) (ν : Law Ω)
  (eval : H → Cube α → Ω → Bool) (A : Learner (Cube α) H m)

def SparseGap (J : Type) [Fintype J] [DecidableEq J] (b k M : ℕ) (γ : ℝ) :=
  ∃ D : (Fin M → Fin b → Example (Cube J)) → ℝ,
    Test D ∧ ∀ S : Finset J, S.card = k →
      γ < (((sparseRow h₀ h₁ S).iid b).iid M).mean D -
        (((Law.uniform _).iid b).iid M).mean D

omit [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem layout_equal (hb : b % 2 = 1) (hbk : b*(k+1) ≤ r)
    (S : Finset J) (hS : S.card = k) : EqualBlocks (e.family S) r := by
  refine ⟨e.family_valid _,?_,?_,_,e.family_lengths S⟩
  · simpa only [Layout.family_count,Fintype.card_fin] using hb
  · simpa only [Layout.family_size,Fintype.card_fin,hS] using hbk

include e in
theorem sparse_reduction (hb : b % 2 = 1) (hbk : b*(k+1) ≤ r)
    (hd : (2:ℝ)^b * (b * η) < 1/2)
    {δ : ℝ} (hv : 400 ≤ v) (hd' : 0 < δ) (hvδ : 6 ≤ (v:ℝ)*δ^2)
    (hs : ∀ F : Family α, EqualBlocks F r →
      2/3-1/100 ≤ success ν eval A (labeled (threshold F)) (3/8-δ)) :
    SparseGap h₀ h₁ J b k (m+v) (1/2 - (m+v : ℕ) * binaryLoss b η) := by
  have ho : oddSize (Fin b) := by simpa [oddSize] using hb
  obtain ⟨K,hk,hp⟩ := binary_simulator (J := J) h₀ h₁ ho (by simpa using hd)
  let K' (z : BinaryInput (Fin b) J) := (K z).bind (padExample e.pack)
  let D := sourceTest ν eval A K' v
  refine ⟨fun z => D (regroup (Fin b) J ∘ z),fun _ => source_test _ _ _ _ _ _,?_⟩
  intro S hS
  rw [grouped_mean,grouped_mean,group_sparse,group_null]
  let P := plantedRows S (errors (Fin b) η h₀ h₁)
  have hx := pad_simulator (ε := fun t => t * binaryLoss (Fintype.card (Fin b)) η)
      K e.pack hk (e.target S) P (hp S)
  have ht := transfer_gap ν eval A hv hd' hvδ K' P (Law.uniform _)
    (labeled (threshold (e.family S))) hx.1 (hx.2 _) (hs _ (layout_equal e hb hbk S hS))
  simpa only [Fintype.card_fin] using ht

include e in
theorem passive_tradeoff (hb : b % 2 = 1) (hbk : b*(k+1) ≤ r)
    (hd : (2:ℝ)^b * (b * η) < 1/2)
    (hs : ∀ F : Family α, EqualBlocks F r →
      2/3 ≤ success ν eval A (labeled (threshold F)) (1/4)) :
    SparseGap h₀ h₁ J b k (m+400) (1/2 - (m+400 : ℕ) * binaryLoss b η) := by
  apply sparse_reduction h₀ h₁ e ν eval A hb hbk hd (δ := 1/8)
    (by decide) (by norm_num) (by norm_num)
  intro F hF
  rw [show (3:ℝ)/8 - 1/8 = 1/4 by norm_num]
  linarith [hs F hF]

include e in
theorem hybrid_tradeoff {R : Type} [Fintype R] {q : ℕ} (coins : Law R)
    (B : (Fin m → Example (Cube α)) → R → Plan α H q)
    (hb : b % 2 = 1) (hbk : b*(k+1) ≤ r) (hd : (2:ℝ)^b * (b * η) < 1/2)
    (hs : ∀ F : Family α, EqualBlocks F r →
      2/3 ≤ hybridSuccess eval ν coins B (labeled (threshold F)) (threshold F)) :
    SparseGap h₀ h₁ J b k (m+checkCount q+2000)
      (1/2 - (m+checkCount q+2000 : ℕ) * binaryLoss b η) := by
  apply sparse_reduction h₀ h₁ e ν eval (removeMQ eval ν coins B) hb hbk hd
    (δ := 1/16) (by decide) (by norm_num) (by norm_num)
  intro F hF
  rw [show (3:ℝ)/8 - 1/16 = 5/16 by norm_num]
  exact removeMQ_success eval ν coins B _ _ (hs F hF)

end Juntas
