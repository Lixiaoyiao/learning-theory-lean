import LeanPapers.LowRankCuts.ReadEnvelope

/-! Coefficientwise Walsh majorants and fourth moments of cluster polynomials. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def convolution {R : Type*} [Semiring R] (a b : Cube I → R) (s : Cube I) : R :=
  ∑ p : Cube I × Cube I, if modeXor p.1 p.2 = s then a p.1 * b p.2 else 0

private theorem expansion_convolution {R : Type*} [CommRing R] (cast : ℝ →+* R)
    (a b : Cube I → R) (x : Cube I) :
    (∑ s, convolution a b s * cast (walsh s x)) =
      (∑ s, a s * cast (walsh s x)) * (∑ s, b s * cast (walsh s x)) := by
  calc
    _ = ∑ p : Cube I × Cube I, a p.1 * b p.2 * cast (walsh (modeXor p.1 p.2) x) := by
      simp only [convolution, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← walsh_mul_eq_xor, map_mul]
      ring

/-- There are coefficientwise bounds by nonnegative real Walsh coefficients.
The majorant is evaluated on the same cube. -/
def WalshMajorized (f : Cube I → ℂ) (g : Cube I → ℝ) : Prop :=
  ∃ a : Cube I → ℂ, ∃ c : Cube I → ℝ,
    (∀ x, f x = complexWalshExpansion a x) ∧ (∀ x, g x = ∑ s, c s * walsh s x) ∧
    ∀ s, ‖a s‖ ≤ c s

namespace WalshMajorized

theorem add {f₁ f₂ : Cube I → ℂ} {g₁ g₂ : Cube I → ℝ}
    (h₁ : WalshMajorized f₁ g₁) (h₂ : WalshMajorized f₂ g₂) :
    WalshMajorized (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  obtain ⟨a₁, c₁, hf₁, hg₁, hc₁⟩ := h₁
  obtain ⟨a₂, c₂, hf₂, hg₂, hc₂⟩ := h₂
  refine ⟨fun s => a₁ s + a₂ s, fun s => c₁ s + c₂ s, ?_, ?_, ?_⟩
  · intro x
    simp only [hf₁, hf₂, complexWalshExpansion, add_mul, Finset.sum_add_distrib]
  · intro x
    simp only [hg₁, hg₂, add_mul, Finset.sum_add_distrib]
  · intro s
    exact (norm_add_le _ _).trans (add_le_add (hc₁ s) (hc₂ s))

theorem mul {f₁ f₂ : Cube I → ℂ} {g₁ g₂ : Cube I → ℝ}
    (h₁ : WalshMajorized f₁ g₁) (h₂ : WalshMajorized f₂ g₂) :
    WalshMajorized (fun x => f₁ x * f₂ x) (fun x => g₁ x * g₂ x) := by
  obtain ⟨a₁, c₁, hf₁, hg₁, hc₁⟩ := h₁
  obtain ⟨a₂, c₂, hf₂, hg₂, hc₂⟩ := h₂
  refine ⟨convolution a₁ a₂, convolution c₁ c₂, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rw [hf₁, hf₂]
    exact (expansion_convolution Complex.ofRealHom a₁ a₂ x).symm
  · intro x
    dsimp only
    rw [hg₁, hg₂]
    exact (expansion_convolution (RingHom.id ℝ) c₁ c₂ x).symm
  · intro s
    unfold convolution
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : modeXor p.1 p.2 = s
    · simp only [hp, if_true, norm_mul]
      exact mul_le_mul (hc₁ p.1) (hc₂ p.2) (norm_nonneg _) ((norm_nonneg _).trans (hc₁ p.1))
    · simp [hp]

theorem conj {f : Cube I → ℂ} {g : Cube I → ℝ} (h : WalshMajorized f g) :
    WalshMajorized (fun x => star (f x)) g := by
  obtain ⟨a, c, hf, hg, hc⟩ := h
  refine ⟨fun s => star (a s), c, ?_, hg, ?_⟩
  · intro x
    change (starRingEnd ℂ) (f x) = complexWalshExpansion (fun s => (starRingEnd ℂ) (a s)) x
    simp only [hf, complexWalshExpansion, map_sum, map_mul, Complex.conj_ofReal]
  · intro s
    simpa using hc s

theorem neg {f : Cube I → ℂ} {g : Cube I → ℝ} (h : WalshMajorized f g) :
    WalshMajorized (fun x => -f x) g := by
  obtain ⟨a, c, hf, hg, hc⟩ := h
  refine ⟨fun s => -a s, c, ?_, hg, ?_⟩
  · intro x
    simp only [hf, complexWalshExpansion, neg_mul, Finset.sum_neg_distrib]
  · intro s
    simpa using hc s

theorem zero : WalshMajorized (fun _ : Cube I => 0) (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, by simp [complexWalshExpansion], by simp, by simp⟩

theorem one : WalshMajorized (fun _ : Cube I => 1) (fun _ => 1) := by
  let o : Cube I := fun _ => false
  have ht (x : Cube I) : walsh o x = 1 := by simp [o, walsh, walshBit]
  refine ⟨fun s => if s = o then 1 else 0, fun s => if s = o then 1 else 0, ?_, ?_, ?_⟩
  · intro x
    simp [complexWalshExpansion, ite_mul, ht]
  · intro x
    simp [ite_mul, ht]
  · intro s
    dsimp only
    split <;> norm_num

theorem sum {A : Type*} (S : Finset A) (f : A → Cube I → ℂ) (g : A → Cube I → ℝ)
    (h : ∀ i ∈ S, WalshMajorized (f i) (g i)) :
    WalshMajorized (fun x => ∑ i ∈ S, f i x) (fun x => ∑ i ∈ S, g i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem prod {A : Type*} (S : Finset A) (f : A → Cube I → ℂ) (g : A → Cube I → ℝ)
    (h : ∀ i ∈ S, WalshMajorized (f i) (g i)) :
    WalshMajorized (fun x => ∏ i ∈ S, f i x) (fun x => ∏ i ∈ S, g i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (one (I := I))
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem average_norm_le {f : Cube I → ℂ} {g : Cube I → ℝ} (h : WalshMajorized f g) :
    ‖complexAverage f‖ ≤ average g := by
  obtain ⟨a, c, hf, hg, hc⟩ := h
  have h := walsh_product_majorant (fun _ : Unit => a) (fun _ : Unit => c) (fun _ s => hc s)
  rw [funext hf, funext hg]
  simpa using h

/-- The fourth moment is monotone under coefficientwise majorization,
including the conjugated factors needed for complex-valued witnesses. -/
theorem fourthMoment_le {f : Cube I → ℂ} {g : Cube I → ℝ} (h : WalshMajorized f g) :
    average (fun x => ‖f x‖ ^ 4) ≤ average (fun x => g x ^ 4) := by
  have hmul := h.mul h.conj
  have havg := (hmul.mul hmul).average_norm_le
  have hf (x : Cube I) : f x * star (f x) * (f x * star (f x)) = (↑(‖f x‖ ^ 4) : ℂ) := by
    change (f x * (starRingEnd ℂ) (f x)) * (f x * (starRingEnd ℂ) (f x)) = _
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    ring
  have hcast : complexAverage (fun x => (↑(‖f x‖ ^ 4) : ℂ)) = (↑(average (fun x => ‖f x‖ ^ 4)) : ℂ) := by
    simp [average, complexAverage, Complex.ofReal_mul, Complex.ofReal_inv]
  have hp (x : Cube I) : g x * g x * (g x * g x) = g x^4 := by ring
  simp only [hf, hcast, Complex.norm_real, Real.norm_eq_abs, hp] at havg
  exact (le_abs_self _).trans havg

end WalshMajorized

/-- The positive majorant is computed by evaluating increasing conjunctions on
the envelope supports, regardless of the native literal signs. -/
theorem envelope_majorizes {K : Type*} [Fintype K] (B : K → Finset I) (c : K → ℝ)
    (a : Cube I → ℂ) (ha : ∀ s, ‖a s‖ ≤ ∑ k, c k * envelopeCoeff (B k) s) :
    WalshMajorized (complexWalshExpansion a)
      (fun x => ∑ k, c k * indicator (fun x => ∀ v ∈ B k, x v = true) x) := by
  refine ⟨a, fun s => ∑ k, c k * envelopeCoeff (B k) s, fun _ => rfl, ?_, ha⟩
  intro x
  simp_rw [← envelope_expansion_eq_conjunction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end
end LeanPapers.LowRankCuts
