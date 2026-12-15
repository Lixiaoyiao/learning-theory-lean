import Juntas.Twelve
import Juntas.FirstUpper

/-! The learner-to-XOR version of Proposition 12. The test returned
by the validation reduction works for all supports at once. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {u k m b r : ℕ} {α H Ω κ : Type} [Fintype α] [DecidableEq α] [Fintype H]
    [Fintype Ω] [Fintype κ] [DecidableEq κ]

theorem from_learner [Nonempty (Weight (SupportIndex u) k)]
    (hu : 64 ≤ u) (hk : k ≤ 8*u) (hb : b%2 = 1) (hd : 2*b+1 ≤ 2*u)
    (hbk : b*(k+1) ≤ r) (hm : (6*(m+400))^512 ≤ population u ^ b)
    (e : Layout (Fin b) (SupportIndex u) κ α)
    (ν : Law Ω) (eval : H → Cube α → Ω → Bool) (A : Learner (Cube α) H m)
    (hs : ∀ F : Family α, EqualBlocks F r →
      2/3 ≤ success ν eval A (labeled (Juntas.threshold F)) (1/4)) :
    let h := appropriate (by omega : 6 ≤ u) hk
    ∃ (T : (Fin (m+400) → Fin b → Example (Cube (SupportIndex u))) → ℝ) (ht : Test T),
      MatchGap h T ∧
      (1/2 < recovery (D := xorRows u k) k (search h (repeats u) ht) ∨
        noticeable u (rowBudget u b (m+400))) := by
  let h := appropriate (by omega : 6 ≤ u) hk
  have hg := passive_tradeoff h.target_pos h.target_le e ν eval A hb hbk (binary_diagonal hd) hs
  have he : population u ≤ 2^(4*(2*u)) := by rw [population,show 4*(2*u) = 8*u by ring]
  obtain ⟨T,ht,hT⟩ := SparseGap.one_third (by omega : 128 ≤ 2*u) he hm rfl hg
  exact ⟨T,ht,hT,proposition_12 (by omega) hk (by omega) (by omega) ht hT⟩

variable {N D : Type} [Fintype N] [DecidableEq N]
def indicator2 (S : Finset N) : N → F2 := fun i => if i ∈ S then 1 else 0

theorem planted_apply (A : N → Bin D) (S : Finset N) :
    applyRows A (indicator2 S) = plantedSum A S := by
  simp [plantedSum,applyRows,indicator2,ite_smul]

theorem planted_unique {A : N → Bin D} (ha : NoRelation F2 A (2*k)) {S T : Finset N}
    (hs : S.card ≤ k) (ht : T.card ≤ k) (he : plantedSum A S = plantedSum A T) : S = T := by
  let x := indicator2 S - indicator2 T
  have hu : support x ⊆ S ∪ T := by
    intro i hi
    by_contra hn
    simp at hn
    simp [x,indicator2,hn.1,hn.2] at hi
  have hh : (support x).card ≤ 2*k :=
    (card_le_card hu).trans ((card_union_le S T).trans (by omega))
  have hz : applyRows A x = 0 := by
    rw [← planted_apply,← planted_apply] at he
    simp only [x,applyRows,Pi.sub_apply,sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  have he' : indicator2 S = indicator2 T := sub_eq_zero.mp (ha _ hh hz)
  ext i
  have hx := congrFun he' i
  by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ T <;> simp [indicator2,h₁,h₂] at *

theorem uniqueness_risk (u k : ℕ) :
    (Law.uniform (SupportIndex u → Bin (xorRows u k))).prob (fun A =>
      ∃ S T : Finset (SupportIndex u), S.card = k ∧ T.card = k ∧
        plantedSum A S = plantedSum A T ∧ S ≠ T) ≤
    readRisk 2 (population u) (dimension u+k) k := by
  refine le_trans (Law.prob_mono _ ?_) ((random_independence (K := F2) (2*k)).trans ?_)
  · rintro A ⟨S,T,hs,ht,he,hne⟩ ha
    exact hne (planted_unique ha hs.le ht.le he)
  rw [readRisk,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    show Fintype.card F2 = 2 from ZMod.card _,Nat.cast_pow]

end Juntas.XOR
