import DT.Entropy

/-! Packing by reveals. At each nontrivial posterior, choose a report
giving at least the average information drop. This replaces the random
reveal sequence by a finite induction, with the same counting bound. -/
namespace DT.Info
open Finset
noncomputable section
variable {A B C : Type} [DecidableEq C]
variable (X : Finset B) (F : B → A → C)

def potential (s : Finset A) := ∑ x ∈ X, entropy s (F x)
def total (s : Finset A) := ∑ x ∈ X, ∑ y ∈ X, drop s (F x) (F y)

theorem telescope (s : Finset A) :
    total X F s = ∑ y ∈ X, (potential X F s -
       ∑ a ∈ s.image (F y), potential X F (fibre s (F y) a)) := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold drop potential
  rw [sum_sub_distrib,sum_comm (s := X) (t := s.image (F y))]

def Rich (k : ℕ) (c : ℝ) (a : Finset A) : Prop :=
  ∀ s ⊆ a, 2 ≤ s.card → s.card ≤ k →
    (X.card : ℝ) * ((X.card : ℝ)*c*s.card) ≤ total X F s

variable {X F} {H k : ℕ} {c : ℝ} {a : Finset A}

theorem progress (hx : X.Nonempty) (rich : Rich X F k c a)
    {s : Finset A} (sub : s ⊆ a) (lo : 2 ≤ s.card) (hi : s.card ≤ k) :
    ∃ y ∈ X, (X.card : ℝ)*c*s.card ≤ potential X F s -
      ∑ b ∈ s.image (F y), potential X F (fibre s (F y) b) := by
  have bound := rich s sub lo hi
  rw [telescope] at bound
  by_contra! hn
  have contr := sum_lt_sum_of_nonempty hx hn
  rw [sum_const, nsmul_eq_mul] at contr
  exact (not_lt_of_ge bound) contr

theorem reveal_lower (hx : X.Nonempty) (hp : 0 < H) (hc : 0 < c)
    (short : ∀ x ∈ X, (a.image (F x)).card ≤ H) (rich : Rich X F k c a)
    (n : ℕ) {s : Finset A} (sub : s ⊆ a) (hi : s.card ≤ k) :
    (X.card : ℝ)*c*n*s.card ≤
      potential X F s + (X.card : ℝ)*c*n*(H:ℝ)^n := by
  have h0 (u : Finset A) : 0 ≤ potential X F u :=
    sum_nonneg fun _ _ => entropy_nonneg _ _
  have hH : 1 ≤ (H : ℝ) := by exact_mod_cast hp
  induction n generalizing s with
  | zero => simpa using h0 s
  | succ n ih =>
    by_cases lo : 2 ≤ s.card
    · obtain ⟨y,hy,hy'⟩ := progress hx rich sub lo hi
      have hs : (s.image (F y)).card ≤ H :=
        (card_le_card (image_subset_image sub)).trans (short y hy)
      have aux (b : C) (_ : b ∈ s.image (F y)) :=
        ih ((show fibre s (F y) b ⊆ s from filter_subset ..).trans sub)
          ((card_filter_le s _).trans hi)
      have hb := sum_le_sum aux
      rw [← mul_sum, partition_card, sum_add_distrib, sum_const, nsmul_eq_mul] at hb
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs : ((s.image (F y)).card : ℝ) ≤ H)
        (show 0 ≤ (X.card : ℝ)*c*n*(H:ℝ)^n by positivity)
      have extra : 0 ≤ (X.card : ℝ)*c*(H:ℝ)^(n+1) := by positivity
      rw [Nat.cast_succ, pow_succ]
      rw [pow_succ] at extra
      linarith only [hy',hb,hmul,extra]
    · have h1 : (s.card : ℝ) ≤ (H:ℝ)^(n+1) :=
        le_trans (by exact_mod_cast (by omega : s.card ≤ 1)) (one_le_pow₀ hH)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (le_add_of_nonneg_left (h0 s))

theorem packing (hx : X.Nonempty) (hp : 0 < H) (hc : 0 < c)
    (short : ∀ x ∈ X, (a.image (F x)).card ≤ H) (rich : Rich X F k c a)
    (n : ℕ) (hn : 0 < n) (rounds : 4 * Real.log H ≤ n*c) (hk : 4 * H^n ≤ k) :
    a.card < k := by
  by_contra! h
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq h
  have lower := reveal_lower hx hp hc short rich n sub sz.le
  have upper : potential X F s ≤ (X.card : ℝ) * ((s.card : ℝ) * Real.log H) := by
    exact (sum_le_card_nsmul X (fun x => entropy s (F x)) _ (fun x hx' =>
      entropy_bound s _ hp ((card_le_card (image_subset_image sub)).trans
        (short x hx')))).trans_eq (nsmul_eq_mul ..)
  have hz : 4 * (H:ℝ)^n ≤ s.card := by
    rw [sz]
    exact_mod_cast hk
  have fact : 0 < (X.card : ℝ)*c*n := by
    have := card_pos.mpr hx
    positivity
  have h1 := mul_le_mul_of_nonneg_left hz fact.le
  have h2 := mul_le_mul_of_nonneg_left rounds (show 0 ≤ (X.card : ℝ) * s.card by positivity)
  have ht : 0 < (X.card : ℝ)*c*n*(H:ℝ)^n := by positivity
  linarith only [lower,upper,h1,h2,ht]

end
end DT.Info
