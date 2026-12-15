import Juntas.PairGap
import Juntas.Coupon
import Juntas.Concentration
import Juntas.Experiments

/-! Theorem 2: exact reconstruction from labeled pairs. Only the first
endpoint of the second independent batch is needed for lookup. -/
noncomputable section
open Finset Real
open scoped Classical

namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m r : ℕ} {ρ : ℝ}

def estimatedSupport (ρ : ℝ) (r : ℕ) (data : Fin m → Cube ι × Cube ι)
    (labels : Fin m → Bool × Bool) : Finset ι :=
  univ.filter fun i => pairGap ρ r/2 <
    (∑ k, signBit (labels k).1 * signBit (labels k).2 *
      (signBit ((data k).1 i ^^ (data k).2 i) - ρ)) / (m : ℝ)

def pairLabels (f : Cube ι → Bool) (data : Fin m → Cube ι × Cube ι) : Fin m → Bool × Bool :=
  fun k => (f (data k).1, f (data k).2)

theorem support_error (h₀ : 0 < ρ) (h₁ : ρ < 1) {f : Cube ι → Bool}
    (hf : IsJunta f r) (hm : 0 < m) :
    ((pairLaw ρ h₀.le h₁.le ι).iid m).prob
      (fun xs => estimatedSupport ρ r xs (pairLabels f xs) ≠ actualSupport f)
    ≤ Fintype.card ι * (2 * exp (-(m:ℝ) * (pairGap ρ r / 3)^2 / (2*2^2))) := by
  let μ := pairLaw ρ h₀.le h₁.le ι
  have he := pairGap_pos h₀ h₁ r
  have hb (i : ι) (x : Cube ι × Cube ι) : |pairScore ρ f i x - 0| ≤ 2 := by
    rw [sub_zero]
    exact pairScore_bounds h₀.le h₁.le f i x
  refine le_trans ((μ.iid m).prob_mono ?_) (μ.simultaneous hb (by norm_num)
    (show 0 < pairGap ρ r / 3 by positivity) hm)
  intro xs hn
  by_contra! h
  apply hn
  exact support_by_threshold h₀ h₁ hf (fun i => empirical (pairScore ρ f i) xs)
    (fun i => (h i).le)

theorem pair_sample_bound (n m : ℕ) {g : ℝ} (hm : 1728 * (n:ℝ) ≤ m * g^2) :
    (n:ℝ) * (2 * exp (-(m:ℝ) * (g/3)^2 / (2*2^2))) ≤ 1/12 := by
  rw [show -(m:ℝ) * (g/3)^2 / (2*2^2) = -((m:ℝ)*g^2/72) by ring,exp_neg]
  have h := Real.add_one_le_exp ((m:ℝ)*g^2/72)
  have hp := exp_pos ((m:ℝ)*g^2/72)
  field_simp
  linarith

/-- Probability of omitting a support pattern when only the first endpoints are used. -/
theorem pair_uncovered (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (S : Finset ι) (hr : S.card ≤ r) :
    ((pairLaw ρ h₀ h₁ ι).iid (draws r)).prob
      (fun xs => ¬ Covers (fun k => (xs k).1) S) ≤ 1/4 := by
  let μ := pairLaw ρ h₀ h₁ ι
  let P := fun (xs : Fin (draws r) → Cube ι × Cube ι) (z : Cube S) =>
    ∀ i, (fun l : S => (xs i).1 l) ≠ z
  have hpoint (z : Cube S) :
      (μ.iid (draws r)).prob (fun xs => P xs z) ≤ (1/2 : ℝ)^(r+2) := by
    let A := fun x : Cube ι × Cube ι => (fun i : S => x.1 i) = z
    have he : μ.prob A = 1/(2:ℝ)^S.card := by
      unfold Law.prob μ
      rw [mean_pairLaw]
      change (noiseLaw ρ h₀ h₁ ι).mean (fun _ => mass (fun x : Cube ι =>
        (fun i : S => x i) = z)) = _
      rw [Law.mean_const,cylinder_mass]
    have hle : 1 / ((2^r : ℕ) : ℝ) ≤ μ.prob A := by
      rw [he,Nat.cast_pow,Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hr)
    have hneg := μ.prob_nonneg (fun y => ¬ A y)
    rw [Law.prob_not] at hneg
    rw [show (fun xs => P xs z) = (fun xs : Fin (draws r) → Cube ι × Cube ι =>
      ∀ i, ¬ A (xs i)) from rfl, Law.prob_iid_all μ (fun x => ¬A x), Law.prob_not,draws,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hneg _) (miss_block (by positivity) hle (by linarith)) _
  calc
    _ ≤ (μ.iid (draws r)).prob (fun xs => ∃ z, P xs z) := by
      apply Law.prob_mono
      intro xs hn
      unfold Covers at hn
      exact (not_forall.mp hn).elim fun z hz => ⟨z,fun i hi => hz ⟨i,hi⟩⟩
    _ ≤ _ := Law.prob_union _ P
    _ ≤ ∑ _ : Cube S, (1/2 : ℝ)^(r+2) := sum_le_sum fun z _ => hpoint z
    _ = 2^S.card * (1/2 : ℝ)^(r+2) := by simp
    _ ≤ 2^r * (1/2 : ℝ)^(r+2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ = 1/4 := by rw [pow_add,div_pow,one_pow]; field_simp; norm_num

def pairLearn (ρ : ℝ) (r : ℕ) (x : Fin m → Cube ι × Cube ι)
    (l : Fin m → Bool × Bool) (y : Fin (draws r) → Cube ι × Cube ι)
    (w : Fin (draws r) → Bool × Bool) : Cube ι → Bool :=
  lookup (fun k => (y k).1) (fun k => (w k).1) (estimatedSupport ρ r x l)

theorem Law.prob_fst {α β : Type} [Fintype α] [Fintype β]
    (p : Law α) (q : Law β) (P : α → Prop) :
    (p.prodLaw q).prob (fun z => P z.1) = p.prob P := by
  unfold Law.prob
  rw [Law.mean_prodLaw]
  apply congrArg p.mean
  funext x
  by_cases h : P x <;> simp [h]

theorem Law.prob_snd {α β : Type} [Fintype α] [Fintype β]
    (p : Law α) (q : Law β) (P : β → Prop) :
    (p.prodLaw q).prob (fun z => P z.2) = q.prob P := by
  unfold Law.prob
  rw [Law.mean_prodLaw]
  exact p.mean_const (q.prob P)

theorem pairs_exact (h₀ : 0 < ρ) (h₁ : ρ < 1) {f : Cube ι → Bool}
    (hf : IsJunta f r) (hm : 0 < m)
    (hm' : 1728 * (Fintype.card ι : ℝ) ≤ m * (pairGap ρ r)^2) :
    let μ := pairLaw ρ h₀.le h₁.le ι
    2/3 ≤ ((μ.iid m).prodLaw (μ.iid (draws r))).prob (fun z =>
      pairLearn ρ r z.1 (pairLabels f z.1) z.2 (pairLabels f z.2) = f) := by
  let μ := pairLaw ρ h₀.le h₁.le ι
  have ha := (support_error h₀ h₁ hf hm).trans (pair_sample_bound _ _ hm')
  obtain ⟨S,hS,hdep⟩ := hf
  have hb := pair_uncovered h₀.le h₁.le (actualSupport f)
    ((card_le_card (actualSupport_min hdep)).trans hS)
  let P := fun (x : Fin m → Cube ι × Cube ι) => estimatedSupport ρ r x (pairLabels f x) ≠ actualSupport f
  let Q := fun (y : Fin (draws r) → Cube ι × Cube ι) => ¬ Covers (fun k => (y k).1) (actualSupport f)
  have hp : ((μ.iid m).prodLaw (μ.iid (draws r))).prob (fun z => P z.1) ≤ 1/12 := by
    rw [Law.prob_fst]
    exact ha
  have hq : ((μ.iid m).prodLaw (μ.iid (draws r))).prob (fun z => Q z.2) ≤ 1/4 := by
    rw [Law.prob_snd]
    exact hb
  rw [show (2:ℝ)/3 = 1-(1/12+1/4) by norm_num]
  apply Law.prob_bad_union _ hp hq
  intro z h₁' h₂'
  have hh : estimatedSupport ρ r z.1 (pairLabels f z.1) = actualSupport f :=
    not_not.mp h₁'
  unfold pairLearn
  rw [hh]
  apply lookup_eq (fun _ => rfl) (depends_actualSupport f) (Subset.refl _) (not_not.mp h₂')
  rintro ⟨i,j,hij,hm⟩
  exact hij (depends_actualSupport f _ _ hm)



def pairedCount (r b : ℕ) := 2^((2*(b+1)+1)*r+12)

/-- Explicit 2^(O(r(b+1))) pair budget at correlation 2^(-b).
For r = floor(log₂ n) one has n < 2^(r+1). -/
theorem pairedCount_sufficient {n b r : ℕ} (hb : 1 ≤ b) (hn : n ≤ 2^(r+1)) :
    1728 * (n:ℝ) ≤ (pairedCount r b : ℝ) * pairGap (1/2^b) r ^ 2 := by
  have ht : (2:ℝ) ≤ 2^b := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
  have hp : (1:ℝ) / 2^b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
  have hz : (0:ℝ) < 1/2^b := by positivity
  have hm : (1:ℝ) / 2^((b+1)*r) ≤ pairGap (1/2^b) r := by
    rw [pairGap,add_mul,one_mul,pow_add,pow_mul]
    calc
      _ = (1/2 : ℝ) * (2/2^r) * (1/2^b)^r := by rw [div_pow,one_pow]; ring
      _ ≤ _ := by
        have hh : (1:ℝ)/2 ≤ 1 - (1/2^b : ℝ)^2 := by nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity))
          (pow_le_pow_of_le_one hz.le (by linarith) (Nat.sub_le r 1))
          (by positivity) (mul_nonneg (by linarith) (by positivity))
  have hn' : (n:ℝ) ≤ 2^(r+1) := by exact_mod_cast hn
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (by positivity : (0:ℝ) ≤ pairedCount r b))
  unfold pairedCount
  push_cast
  rw [show (2*(b+1)+1)*r+12 = (b+1)*r*2+(r+1)+11 by ring, pow_add, pow_add, pow_mul]
  rw [div_pow,one_pow]
  field_simp
  linarith

end Juntas
