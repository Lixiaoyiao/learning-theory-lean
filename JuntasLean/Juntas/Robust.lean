import Juntas.Immunity
import Juntas.DualWords
import Juntas.Separation

/-! Robust spanning from the pullback of every binary functional.
The deleted positions may be arbitrary, including response positions. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Module F2 K] [Fintype K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

def restrictedMap (H : J → L → K) (B : Finset (J ⊕ L)) :
    (J ⊕ L → K) →ₗ[F2] (L → K) where
  toFun x := systematic H (truncateAt B x)
  map_add' x y := by rw [trunc_add,map_add]
  map_smul' a x := by
    have h₀ : truncateAt B (0 : J ⊕ L → K) = 0 := by funext i; simp [truncateAt]
    rcases f2_cases a with rfl|rfl <;> simp [h₀]

omit [Fintype K] [Fintype L] in
theorem surviving_symbol {H : J → L → K} {B : Finset (J ⊕ L)}
    {l : Dual2 (L → K)} (hl : LinearMap.range (restrictedMap H B) ≤ LinearMap.ker l)
    {j : J} (hj : Sum.inl j ∉ B) : pullWord l (H j) = 0 := by
  apply LinearMap.ext
  intro x
  let u : J ⊕ L → K := fun p => if p = Sum.inl j then x else 0
  have ht : truncateAt B u = u := by
    funext i
    by_cases he : i = Sum.inl j
    · subst i; simp [truncateAt,hj]
    simp [truncateAt,u,he]
  have hh : restrictedMap H B u = x • H j := by
    change systematic H (truncateAt B u) = _
    rw [ht]
    simp [systematic,applyRows,u,ite_smul,Function.comp_def]
    rfl
  exact hl ⟨u,hh⟩

omit [Fintype K] in
theorem not_robust {H : J → L → K} (h : ¬Robust (systematic H)) :
    ∃ l : Dual2 (L → K), l ≠ 0 ∧ ∃ B : Finset J,
      4*B.card ≤ Fintype.card J + Fintype.card L ∧ ∀ i ∉ B, pullWord l (H i) = 0 := by
  unfold Robust at h
  push Not at h
  obtain ⟨S,hs,hn⟩ := h
  have hh : LinearMap.range (restrictedMap H S) < ⊤ :=
    lt_top_iff_ne_top.mpr (fun he => hn (LinearMap.range_eq_top.mp he))
  obtain ⟨l,hl,hk⟩ := (LinearMap.range (restrictedMap H S)).exists_le_ker_of_lt_top hh
  let B := univ.filter (fun j => Sum.inl j ∈ S)
  have hc : B.card ≤ S.card := by
    apply card_le_card_of_injOn Sum.inl
    · exact fun _ hi => (mem_filter.mp hi).2
    exact fun _ _ _ _ he => Sum.inl.inj he
  rw [Fintype.card_sum] at hs
  refine ⟨l,hl,B,by omega,fun i hi => surviving_symbol hk ?_⟩
  exact fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem zero_restrictions (S : Finset J) (l : Dual2 (L → K)) (hl : l ≠ 0) :
    (Law.uniform (J → L → K)).prob (fun H => ∀ i ∉ S, pullWord l (H i) = 0) =
      (1 / (Fintype.card K:ℝ)) ^ (Fintype.card J - S.card) := by
  have hu : (Law.uniform _).map (pullWord l) = Law.uniform _ := by
    apply uniform_of_action
    intro a
    obtain ⟨v,rfl⟩ := all_pulls l hl a
    exact ⟨Equiv.addRight v,fun y => pull_add l y v⟩
  let f (i : J) (x : L → K) := if i ∉ S → pullWord l x = 0 then (1:ℝ) else 0
  have hm (i : J) : (Law.uniform (L → K)).mean (f i) =
      if i ∈ S then 1 else 1/(Fintype.card K:ℝ) := by
    by_cases hi : i ∈ S
    · simp [f,hi]
    have he := congrArg (fun p => Law.w p 0) hu
    dsimp only at he
    rw [Law.map_w] at he
    rw [if_neg hi]
    refine Eq.trans (b := (Law.uniform (L → K)).prob (fun v => pullWord l v = 0)) ?_ ?_
    · apply congrArg (Law.mean _)
      funext v
      by_cases hx : pullWord l v = 0 <;> simp [f,hi,hx]
    rw [he]
    simp only [Law.uniform,card_dual]
  rw [Law.prob,← Law.uniform_pi]
  refine Eq.trans ?_ ((Law.mean_piLaw (fun _ : J => Law.uniform (L → K)) f).trans ?_)
  · apply congrArg (Law.mean _)
    funext H
    by_cases h : ∀ i ∉ S, pullWord l (H i) = 0
    · rw [if_pos h]
      symm
      apply prod_eq_one
      exact fun i _ => if_pos (h i)
    rw [if_neg h]
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_neg (fun he => hne (he hi))
  simp_rw [hm]
  rw [prod_ite,prod_const_one,one_mul,prod_const]
  have he : univ.filter (fun i => i ∉ S) = univ \ S := by ext; simp
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ]


set_option exponentiation.threshold 1024 in
theorem robust_probability (c : Codec K) (hL : 2*Fintype.card L ≤ Fintype.card J) :
    (Law.uniform (J → L → K)).prob (fun H => ¬Robust (systematic H)) ≤
      1/(2:ℝ)^(63*Fintype.card J) := by
  let k := Fintype.card J
  let n := Fintype.card L
  let b := (k+n)/4
  let X := Dual2 (L → K) × Finset J
  let P (p : X) (H : J → L → K) :=
    p.1 ≠ 0 ∧ 4*p.2.card ≤ k+n ∧ ∀ i ∉ p.2, pullWord p.1 (H i) = 0
  let Q := (Fintype.card K:ℝ)
  have hq : 1 ≤ Q := by
    unfold Q
    exact_mod_cast Fintype.card_pos
  have hp (p : X) : (Law.uniform _).prob (P p) ≤ (1/Q)^(k-b) := by
    by_cases h : p.1 ≠ 0 ∧ 4*p.2.card ≤ k+n
    · refine le_trans (Law.prob_mono _ (Q := fun H => ∀ i ∉ p.2, pullWord p.1 (H i) = 0)
        (fun _ he => he.2.2)) ?_
      rw [zero_restrictions p.2 p.1 h.1]
      apply pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith : 0 < Q)).mpr hq)
      have := h.2
      unfold b k n
      omega
    have he (H : J → L → K) : ¬P p H := fun hx => h ⟨hx.1,hx.2.1⟩
    simp only [Law.prob,he,if_false,Law.mean_const]
    positivity
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ P (fun p _ => hp p)).trans ?_)
  · intro H hh
    obtain ⟨l,hl,B,hb,he⟩ := not_robust hh
    exact ⟨(l,B),mem_univ _,hl,hb,he⟩
  have he : Fintype.card X = (Fintype.card K)^n * 2^k := by
    unfold X
    rw [Fintype.card_prod,card_dual,Fintype.card_fun,Fintype.card_finset]
  rw [card_univ,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,one_pow,mul_one_div]
  unfold Q
  rw [c.cardinal,Nat.cast_pow,Nat.cast_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold b k n
  omega

end Juntas.Decoding
