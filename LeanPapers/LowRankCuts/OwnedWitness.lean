import LeanPapers.LowRankCuts.GridExtraction

/-! Coefficientwise unbiasedness for the marked witness, including overlapping owners. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {J V P : Type*} [Fintype J] [Fintype V] [Fintype P]

/-- Each regular mode is multiplied by the mark of its single owner. -/
def ownedFactor {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ) (marks : V → ℂ) (j : J) : ℂ :=
  ∑ k, c j k * (if reg j then marks (owner j k) else 1)

private def ownedMultiplicity {K : J → Type*}
    (reg : J → Bool) (owner : ∀ j, K j → V) (k : ∀ j, K j) (v : V) : ℕ :=
  ((Finset.univ.filter fun j => reg j).filter fun j => owner j (k j) = v).card

omit [Fintype V] in
private theorem owned_multiplicity_le {K : J → Type*} (reg : J → Bool) (owner : ∀ j, K j → V)
    (support : J → Finset V) (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ support j)).card ≤ r)
    (ho : ∀ j k, reg j → owner j k ∈ support j) (k : ∀ j, K j) (v : V) :
    ownedMultiplicity reg owner k v ≤ r := by
  apply (Finset.card_le_card ?_).trans (hread v)
  intro i hi
  have hi₁ := (Finset.mem_filter.mp hi).1
  have hi₂ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂ ▸ ho i (k i) (Finset.mem_filter.mp hi₁).2⟩

private theorem owned_factor_expand {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ) (marks : V → ℂ) :
    (∏ j, ownedFactor reg owner c marks j) =
      ∑ k : ∀ j, K j, (∏ j, c j (k j)) * ∏ v, marks v ^ ownedMultiplicity reg owner k v := by
  unfold ownedFactor
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib]
  apply congrArg ((∏ j, c j (k j)) * ·)
  rw [← Finset.prod_filter]
  let T := Finset.univ.filter fun j => reg j
  change (∏ j ∈ T, marks (owner j (k j))) = _
  rw [← Finset.prod_fiberwise_of_maps_to' (t := (Finset.univ : Finset V))
    (g := fun i => owner i (k i)) (fun _ _ => Finset.mem_univ _) marks]
  simp only [ownedMultiplicity, Finset.prod_const, T]

/-- Keeping the distinction between regular and exceptional factors, the expected marked
product is the unmarked product whenever the active owners obey the read bound. -/
theorem ownedFactor_product_expect {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ)
    (support : J → Finset V) (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ support j)).card ≤ r)
    (ho : ∀ j k, reg j → owner j k ∈ support j) (mass : P → ℝ) (mark : P → ℂ)
    (hMass : (∑ p, mass p) = 1) (hMark : ∀ b, 0 < b → b ≤ r → (∑ p, (mass p : ℂ) * mark p ^ b) = 1) :
    (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) * ∏ j, ownedFactor reg owner c (mark ∘ σ) j) =
      ∏ j, ∑ k, c j k := by
  simp only [owned_factor_expand, Function.comp_apply]
  rw [independent_marker_polynomial r mass mark (fun k : ∀ j, K j => ∏ j, c j (k j))
    (ownedMultiplicity reg owner) hMass hMark
    (fun k v => owned_multiplicity_le reg owner support r hread ho k v)]
  exact (Fintype.prod_sum c).symm

omit [Fintype V] in
private theorem normalized_owned_product {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ) (marks : V → ℂ) {R : ℂ} (hR : R ≠ 0) :
    R ^ (Finset.univ.filter fun i => reg i).card * (∏ j, ownedFactor reg owner c (fun v => marks v / R) j) =
      ∏ j, ownedFactor reg owner c marks j := by
  have h := (Finset.prod_filter (s := Finset.univ) (p := fun j : J => reg j) (f := fun _ => R))
  rw [Finset.prod_const] at h
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold ownedFactor
  by_cases hj : reg j
  · simp only [hj, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = c j k * ((marks (owner j k) / R) * R) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hR]
  · simp [hj]

omit [Fintype J] [Fintype V] in
private theorem ownedFactor_neg_coeff {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ) (marks : V → ℂ) (j : J) :
    ownedFactor reg owner (fun j k => -c j k) marks j = -ownedFactor reg owner c marks j := by
  simp only [ownedFactor, neg_mul, Finset.sum_neg_distrib]

private theorem owned_subset_expect {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → ℂ) (support : J → Finset V)
    (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ support j)).card ≤ r)
    (ho : ∀ j k, reg j → owner j k ∈ support j) (mass : P → ℝ) (mark : P → ℂ)
    (hMass : (∑ p, mass p) = 1) (hMark : ∀ b, 0 < b → b ≤ r → (∑ p, (mass p : ℂ) * mark p ^ b) = 1)
    {R : ℂ} (hR : R ≠ 0) (S : Finset J) :
    (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) * (R ^ (S.filter fun j => reg j).card *
      (∏ j ∈ S, -ownedFactor reg owner c (fun v => mark (σ v) / R) j))) =
      ∏ j ∈ S, -(∑ k, c j k) := by
  let e (i : S) := reg i.val
  let o (i : S) := owner i.val
  let a (i : S) (k : K i.val) := -c i.val k
  let U (i : S) := support i.val
  have hrd (v : V) : (Finset.univ.filter (fun i : S => v ∈ U i)).card ≤ r := by
    apply (Finset.card_le_card_of_injOn Subtype.val (t := Finset.univ.filter (fun j => v ∈ support j))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) Subtype.val_injective.injOn).trans
    exact hread v
  have hcard : (Finset.univ.filter (fun i : S => e i)).card = (S.filter fun j => reg j).card := by
    change ((Finset.univ : Finset S).filter (fun i => reg i.val)).card = _
    rw [Finset.univ_eq_attach S, Finset.filter_attach (fun j : J => reg j = true) S, Finset.card_map, Finset.card_attach]
  have hσ (σ : V → P) : (R ^ (S.filter fun j => reg j).card) *
      (∏ j ∈ S, -ownedFactor reg owner c (fun v => mark (σ v) / R) j) =
      ∏ j : S, ownedFactor e o a (mark ∘ σ) j := by
    rw [← hcard, ← Finset.prod_attach, Finset.attach_eq_univ]
    simp only [← ownedFactor_neg_coeff]
    exact normalized_owned_product e o a (mark ∘ σ) hR
  simp_rw [hσ]
  rw [ownedFactor_product_expect e o a U r hrd (fun i k h => ho i.val k h) mass mark hMass hMark]
  simp only [a, Finset.sum_neg_distrib]
  simpa only [Finset.attach_eq_univ] using
    (Finset.prod_attach S (fun j : J => -(∑ k, c j k)))

/-- The selected-center witness is unbiased after extracting the actual truncated grid
polynomial. The read bound is applied to the owner multiplicities inside each monomial. -/
theorem ownedGridWitness_expect {Ω : Type*} {K : J → Type*} [∀ j, Fintype (K j)]
    (reg : J → Bool) (owner : ∀ j, K j → V) (c : ∀ j, K j → Ω → ℂ) (support : J → Finset V)
    (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun j => v ∈ support j)).card ≤ r)
    (ho : ∀ j k, reg j → owner j k ∈ support j) (mass : P → ℝ) (mark : P → ℂ)
    (hMass : (∑ p, mass p) = 1) (hMark : ∀ b, 0 < b → b ≤ r → (∑ p, (mass p : ℂ) * mark p ^ b) = 1)
    (ℓ : ℕ) (R : ℝ) (hR : R ≠ 0) (a₀ : ℂ) (P₀ : Ω → ℂ) (x : Ω) :
    (∑ σ : V → P, (∏ v, (mass (σ v) : ℂ)) *
      gridWitness ℓ R a₀ P₀ (fun (k : RootGridIndex (Fintype.card J)) y =>
        markerProduct reg (ownedFactor reg owner (fun j i => c j i y) (fun v => mark (σ v) / (R : ℂ)))
          (rootGridNode _ k.1) (rootGridNode _ k.2)) x) =
      1 - 2 * a₀ * (P₀ x * (∑ S : Finset J, if S.card ≤ ℓ then (∏ j ∈ S, -(∑ k, c j k x)) else 0)) := by
  have hR' : (R : ℂ) ≠ 0 := fun hz => hR (Complex.ofReal_eq_zero.mp hz)
  let w (σ : V → P) := ∏ v, (mass (σ v) : ℂ)
  have hW : (∑ σ, w σ) = 1 := by
    simpa only [pow_zero, Finset.prod_const_one, mul_one, w] using
      independent_marker_monomial r mass mark (fun _ : V => 0) hMass hMark (fun _ => Nat.zero_le _)
  let F (σ : V → P) (S : Finset J) := if S.card ≤ ℓ then (R : ℂ) ^ (S.filter fun j => reg j).card *
    ∏ j ∈ S, -ownedFactor reg owner (fun j i => c j i x) (fun v => mark (σ v) / (R : ℂ)) j else 0
  have hF (S : Finset J) : (∑ σ, w σ * F σ S) = if S.card ≤ ℓ then (∏ j ∈ S, -(∑ k, c j k x)) else 0 := by
    by_cases hs : S.card ≤ ℓ
    · simp only [F, if_pos hs, w]
      exact owned_subset_expect reg owner (fun j k => c j k x) support r hread ho mass mark hMass hMark hR' S
    · simp [F, hs]
  simp only [gridWitness, readGrid_markerProduct_eq_subset_sum]
  change (∑ σ, w σ * (1 - 2 * a₀ * (P₀ x * ∑ S, F σ S))) = _
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hW]
  congr 1
  have hsum : (∑ σ, w σ * ∑ S, F σ S) =
      ∑ S : Finset J, if S.card ≤ ℓ then (∏ j ∈ S, -(∑ k, c j k x)) else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hF]
  calc
    _ = (2 * a₀ * P₀ x) * (∑ σ, w σ * ∑ S, F σ S) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hsum]; ring

end

end LeanPapers.LowRankCuts
