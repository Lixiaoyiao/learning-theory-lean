import DT.Sampling

/-! Select one colouring simultaneously controlling the sample size,
all defects and sampled defects. -/
namespace DT.Sample
open Finset
variable {A : Type} [DecidableEq A] [Fintype A] {r : ℕ} (z : Fin r)
variable (bad : Draw A r → Finset A)

theorem transpose (s : Finset A) (sub : ∀ ω, bad ω ⊆ s) :
    (∑ ω, (bad ω).card) = ∑ x ∈ s, #{ω | x ∈ bad ω} := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [← card_filter]
  exact congrArg Finset.card (show bad ω = _ by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨sub ω h,h⟩,fun h => (mem_filter.mp h).2⟩)

theorem sampled (s : Finset A) (sub : ∀ ω, bad ω ⊆ s)
    (ind : ∀ x, ∀ ω ψ : Draw A r, (∀ y, y ≠ x → ω y = ψ y) → (x ∈ bad ω ↔ x ∈ bad ψ)) :
    r * (∑ ω, (bad ω ∩ pick z s ω).card) = ∑ ω, (bad ω).card := by
  rw [transpose (fun ω => bad ω ∩ pick z s ω) s
    (fun ω => inter_subset_left.trans (sub ω)), transpose bad s sub, mul_sum]
  apply sum_congr rfl
  intro x hx
  have eq := unbiased z x (fun ω => if x ∈ bad ω then 1 else 0)
    (fun ω ψ h => by simp [ind x ω ψ h])
  rw [card_filter,card_filter]
  apply Eq.trans _ eq
  apply congrArg (r * ·)
  apply sum_congr rfl
  intro ω _
  by_cases h : ω x = z <;> simp [pick,hx,h]

theorem choose_sample (s : Finset A) {b : ℕ} (hb : 0 < b)
    (hp : 0 < Fintype.card A) (hr : 0 < r)
    (sub : ∀ ω, bad ω ⊆ s)
    (ind : ∀ x, ∀ ω ψ : Draw A r, (∀ y, y ≠ x → ω y = ψ y) → (x ∈ bad ω ↔ x ∈ bad ψ))
    (small : 4 * (∑ ω, (bad ω).card) ≤ N A r * (r*b)) :
    ∃ ω, r * (pick z s ω).card ≤ 2 * Fintype.card A ∧
      (bad ω).card ≤ r*b ∧ (bad ω ∩ pick z s ω).card ≤ b := by
  let M := Fintype.card A
  let score (ω : Draw A r) := (r*b) * (r*(pick z s ω).card) +
    2*M * ((bad ω).card + r*(bad ω ∩ pick z s ω).card)
  have hs : (∑ ω, score ω) ≤ N A r * (2*M * (r*b)) := by
    unfold score
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
      first, sampled z bad s sub ind]
    have sm : s.card ≤ M := card_le_univ _
    nlinarith only [Nat.mul_le_mul_left M small, Nat.mul_le_mul_left (r*b*N A r) sm]
  letI : Nonempty (Draw A r) := ⟨fun _ => z⟩
  obtain ⟨ω,_,hle⟩ := exists_min_image univ score univ_nonempty
  have hsum := (sum_le_sum hle).trans hs
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at hsum
  have hω := Nat.le_of_mul_le_mul_left hsum (show 0 < N A r from Fintype.card_pos)
  unfold score at hω
  have h1 := (Nat.le_add_right ..).trans hω
  have h2 := (Nat.le_add_left ..).trans hω
  rw [mul_comm (2*M)] at h1
  have h3 := Nat.le_of_mul_le_mul_left h2 (show 0 < 2*M from Nat.mul_pos (by decide) hp)
  exact ⟨ω,Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hr hb),
    (Nat.le_add_right ..).trans h3,Nat.le_of_mul_le_mul_left ((Nat.le_add_left ..).trans h3) hr⟩

end DT.Sample
