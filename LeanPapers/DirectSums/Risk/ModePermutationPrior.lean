import LeanPapers.DirectSums.Risk.EmpiricalMode
import LeanPapers.DirectSums.Risk.PoolPathStatistics

/-! The symmetric finite permutation prior makes first-occurrence mode Bayes-optimal. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def labelLikelihood {Y : Type*} {n : ℕ} (p : Y → ℝ) (s : Fin n → Y) : ℝ :=
  ∏ i, p (s i)

private theorem labelLikelihood_count {Y : Type*} [Fintype Y] {n : ℕ} (p : Y → ℝ) (s : Fin n → Y) :
    labelLikelihood p s = ∏ y, p y ^ sampleLabelCount Finset.univ s y := by
  simpa only [labelLikelihood, sampleLabelCount, Finset.prod_const] using (Finset.prod_fiberwise' Finset.univ s p).symm

private theorem labelLikelihood_pair_factor {Y : Type*} [Fintype Y] {n : ℕ} (p : Y → ℝ) (s : Fin n → Y)
    {a b : Y} (hab : a ≠ b) :
    labelLikelihood p s = (p a ^ sampleLabelCount Finset.univ s a) * (p b ^ sampleLabelCount Finset.univ s b) *
      ∏ z ∈ (Finset.univ.erase a).erase b, p z ^ sampleLabelCount Finset.univ s z := by
  let f (y : Y) := p y ^ sampleLabelCount Finset.univ s y
  have hA := Finset.prod_erase_mul (Finset.univ : Finset Y) f (Finset.mem_univ a)
  have hB := Finset.prod_erase_mul (Finset.univ.erase a : Finset Y) f (Finset.mem_erase.mpr ⟨Ne.symm hab,Finset.mem_univ b⟩)
  rw [labelLikelihood_count]
  change (∏ y, f y) = f a * f b * ∏ z ∈ (Finset.univ.erase a).erase b, f z
  rw [← hA, ← hB]
  ring

private theorem mass_count_contrast_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m n : ℕ} (hm : n ≤ m) :
    0 ≤ (a-b)*(a^m*b^n - b^m*a^n) := by
  let k := m-n
  have he : m = n+k := (Nat.add_sub_of_le hm).symm
  have he' : (a-b)*(a^m*b^n - b^m*a^n) = (a^n*b^n)*((a-b)*(a^k-b^k)) := by
    rw [he, pow_add, pow_add]
    ring
  rw [he']
  apply mul_nonneg (by positivity)
  by_cases hab : a ≤ b
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _))
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hab)) (sub_nonneg.mpr (pow_le_pow_left₀ hb (le_of_not_ge hab) _))

private theorem swapped_likelihood_pair_nonneg {Y : Type*} [Fintype Y] {n : ℕ} (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (s : Fin n → Y) {a b : Y} (hab : a ≠ b)
    (hcount : sampleLabelCount Finset.univ s b ≤ sampleLabelCount Finset.univ s a) :
    0 ≤ (p a - p b)*labelLikelihood p s +
      ((p ∘ Equiv.swap a b) a - (p ∘ Equiv.swap a b) b)*labelLikelihood (p ∘ Equiv.swap a b) s := by
  let τ := Equiv.swap a b
  let R : Finset Y := (Finset.univ.erase a).erase b
  let rest := ∏ z ∈ R, p z ^ sampleLabelCount Finset.univ s z
  have htail : (∏ z ∈ R, (p ∘ τ) z ^ sampleLabelCount Finset.univ s z) = rest := by
    apply Finset.prod_congr rfl
    intro z hz
    have h₁ : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have h₂ : z ≠ b := (Finset.mem_erase.mp hz).1
    simp [τ,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hL := labelLikelihood_pair_factor p s hab
  have hL' := labelLikelihood_pair_factor (p ∘ τ) s hab
  change labelLikelihood (p ∘ τ) s = _ * _ * (∏ z ∈ R, (p ∘ τ) z ^ sampleLabelCount Finset.univ s z) at hL'
  rw [htail] at hL'
  rw [hL,hL']
  simp only [Function.comp_apply,τ,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have hrest : 0 ≤ rest := Finset.prod_nonneg (fun z _ => pow_nonneg (hp z) _)
  have h := mul_nonneg (mass_count_contrast_nonneg (hp a) (hp b) hcount) hrest
  change 0 ≤ (p a-p b)*(p a ^ sampleLabelCount Finset.univ s a * p b ^ sampleLabelCount Finset.univ s b * rest) +
    (p b-p a)*(p b ^ sampleLabelCount Finset.univ s a * p a ^ sampleLabelCount Finset.univ s b * rest)
  nlinarith only [h]

/-- A permutation of label probabilities, represented by its inverse indexing map. -/
def permutedLabelLaw {Y : Type*} [Fintype Y] (p : Law Y) (σ : Equiv.Perm Y) : Law Y where
  mass y := p.mass (σ y)
  mass_nonneg y := p.mass_nonneg (σ y)
  sum_mass := (Equiv.sum_comp σ p.mass).trans p.sum_mass

private def posteriorLabelScore {Y : Type*} [Fintype Y] {n : ℕ} (p : Law Y) (s : Fin n → Y) (y : Y) : ℝ :=
  ∑ σ : Equiv.Perm Y, (permutedLabelLaw p σ).mass y * labelLikelihood (permutedLabelLaw p σ).mass s

/-- Under the uniformly permuted prior, posterior scores increase with label counts. -/
theorem posteriorLabelScore_mono_count {Y : Type*} [Fintype Y] {n : ℕ} (p : Law Y) (s : Fin n → Y)
    {a b : Y} (hcount : sampleLabelCount Finset.univ s b ≤ sampleLabelCount Finset.univ s a) :
    posteriorLabelScore p s b ≤ posteriorLabelScore p s a := by
  by_cases hab : a = b
  · rw [hab]
  let τ := Equiv.swap a b
  let e : Equiv.Perm Y ≃ Equiv.Perm Y :=
    { toFun := fun σ => τ.trans σ
      invFun := fun σ => τ.symm.trans σ
      left_inv := fun σ => by ext y; simp
      right_inv := fun σ => by ext y; simp }
  let term (σ : Equiv.Perm Y) := ((permutedLabelLaw p σ).mass a - (permutedLabelLaw p σ).mass b)*
    labelLikelihood (permutedLabelLaw p σ).mass s
  have hpair (σ : Equiv.Perm Y) : 0 ≤ term σ + term (e σ) :=
    swapped_likelihood_pair_nonneg (permutedLabelLaw p σ).mass (permutedLabelLaw p σ).mass_nonneg s hab hcount
  have hs : 0 ≤ ∑ σ, (term σ + term (e σ)) := Finset.sum_nonneg (fun σ _ => hpair σ)
  rw [Finset.sum_add_distrib, Equiv.sum_comp e term] at hs
  unfold term posteriorLabelScore at *
  simp only [sub_mul,Finset.sum_sub_distrib] at hs
  linarith

/-- The first-mode rule maximizes average accuracy over the uniform permutation prior. -/
theorem sum_permuted_accuracy_le_mode {Y : Type*} [Fintype Y] {n : ℕ} (p : Law Y)
    (A : (Fin (n+1) → Y) → Y) :
    (∑ σ : Equiv.Perm Y, (Law.pi (fun _ : Fin (n+1) => permutedLabelLaw p σ)).expect
      (fun s => (permutedLabelLaw p σ).mass (A s))) ≤
    ∑ σ : Equiv.Perm Y, (Law.pi (fun _ : Fin (n+1) => permutedLabelLaw p σ)).expect
      (fun s => (permutedLabelLaw p σ).mass (empiricalLabelMode s)) := by
  simp only [Law.expect,Law.pi]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  have h := posteriorLabelScore_mono_count p s (labelCount_le_empiricalMode s (A s))
  simpa only [posteriorLabelScore,labelLikelihood,mul_comm] using h

/-- First-occurrence tie breaking gives exactly the same modal accuracy at every
permutation of the fixed mass vector. -/
theorem permuted_mode_accuracy_eq {Y : Type*} [Fintype Y] {n : ℕ} (p : Law Y) (σ : Equiv.Perm Y) :
    (Law.pi (fun _ : Fin (n+1) => permutedLabelLaw p σ)).expect
        (fun s => (permutedLabelLaw p σ).mass (empiricalLabelMode s)) =
      (Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => p.mass (empiricalLabelMode s)) := by
  let q := permutedLabelLaw p σ
  have hm : q.map σ = p := by
    ext y
    obtain ⟨a,rfl⟩ := σ.surjective y
    exact Law.mass_map_inj q σ σ.injective a
  let relabel (s : Fin (n+1) → Y) := fun i => σ (s i)
  have hpi : (Law.pi (fun _ : Fin (n+1) => q)).map relabel = Law.pi (fun _ : Fin (n+1) => p) := by
    unfold relabel
    rw [Law.map_pi]
    simp only [hm]
  rw [← hpi,Law.expect_map]
  apply congrArg (Law.pi fun _ : Fin (n+1) => q).expect
  funext s
  change p.mass (σ (empiricalLabelMode s)) = p.mass (empiricalLabelMode (σ ∘ s))
  rw [empiricalLabelMode_comp_injective s σ σ.injective]

/-- For each candidate decision rule, some label permutation makes its accuracy
no better than first-occurrence mode's accuracy at the original mass vector. -/
theorem exists_permutation_accuracy_le_mode {Y : Type*} [Fintype Y] {n : ℕ} (p : Law Y)
    (A : (Fin (n+1) → Y) → Y) :
    ∃ σ : Equiv.Perm Y, (Law.pi (fun _ : Fin (n+1) => permutedLabelLaw p σ)).expect
      (fun s => (permutedLabelLaw p σ).mass (A s)) ≤
      (Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => p.mass (empiricalLabelMode s)) := by
  by_contra! h
  have hu := sum_permuted_accuracy_le_mode p A
  simp only [permuted_mode_accuracy_eq] at hu
  exact (not_lt_of_ge hu) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => h σ))

end LeanPapers.DirectSums.Risk
