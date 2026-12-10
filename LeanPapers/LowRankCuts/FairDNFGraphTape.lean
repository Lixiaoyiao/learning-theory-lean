import LeanPapers.LowRankCuts.FairDNFSampling

/-! Realization of both energy-estimation tapes from independent fair bits. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

def fairOptionPi {I : Type*} [Fintype I] {B : Type*} (f : I → Option B) : Option (I → B) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem fairOptionPi_some_iff {I : Type*} [Fintype I] {B : Type*} (f : I → Option B) (b : I → B) :
    fairOptionPi f = some b ↔ ∀ i, f i = some (b i) := by
  unfold fairOptionPi
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro he i
      rw [← he]
      exact (Option.some_get (h i)).symm
    · intro h'
      funext i
      exact Option.some.inj ((Option.some_get (h i)).trans (h' i))
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      exact (h (fun i => by simp [he i])).elim

def fairOptionProd {A B : Type*} (a : Option A) (b : Option B) : Option (A × B) :=
  a.bind (fun x => b.map (fun y => (x,y)))

@[simp] theorem fairOptionProd_some_iff {A B : Type*} (a : Option A) (b : Option B) (x : A × B) :
    fairOptionProd a b = some x ↔ a = some x.1 ∧ b = some x.2 := by
  cases a <;> cases b <;> cases x <;> simp [fairOptionProd]

theorem fairOptionProd_expect {A B X Y : Type*} [Fintype A] [Fintype B]
    (p : Law A) (q : Law B) (f : A → Option X) (g : B → Option Y) (z : X × Y) :
    (p.prod q).expect (indicator (fun w => fairOptionProd (f w.1) (g w.2) = some z)) =
      p.expect (indicator (fun a => f a = some z.1)) * q.expect (indicator (fun b => g b = some z.2)) := by
  classical
  have he (w : A × B) :
      indicator (fun w => fairOptionProd (f w.1) (g w.2) = some z) w =
        indicator (fun a => f a = some z.1) w.1 * indicator (fun b => g b = some z.2) w.2 := by
    by_cases h₁ : f w.1 = some z.1 <;> by_cases h₂ : g w.2 = some z.2 <;>
      simp [indicator, h₁, h₂]
  rw [funext he, lawExpect_prod_iterated]
  simp only [Law.expect, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def fairMapSamples {A B : Type*} (f : A → Option B) :
    (m : ℕ) → Samples A m → Option (Samples B m)
  | 0, _ => some PUnit.unit
  | m+1, w => fairOptionProd (f w.1) (fairMapSamples f m w.2)

theorem fairMapSamples_expect {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (q : Law B) (f : A → Option B) (u : ℝ)
    (h : ∀ b, p.expect (indicator (fun a => f a = some b)) = u * q.mass b)
    (m : ℕ) (z : Samples B m) :
    (sampleLaw p m).expect (indicator (fun t => fairMapSamples f m t = some z)) =
      u ^ m * (sampleLaw q m).mass z := by
  classical
  induction m with
  | zero =>
    cases z
    rw [sampleLaw, Law.expect_point]
    simp [fairMapSamples, sampleLaw, Law.point, indicator]
  | succ m ih =>
    change ((p.prod (sampleLaw p m)).expect (indicator (fun t =>
      fairOptionProd (f t.1) (fairMapSamples f m t.2) = some z))) = _
    exact (fairOptionProd_expect p (sampleLaw p m) f (fairMapSamples f m) z).trans (by
      rw [h, ih, pow_succ]
      change (u * q.mass z.1) * (u ^ m * (sampleLaw q m).mass z.2) =
        u ^ m * u * (q.mass z.1 * (sampleLaw q m).mass z.2)
      ring)

abbrev FairNoisePairTape (α : ℚ) (m : ℕ) :=
  Bool × Samples (BinaryWord (unsignedBits ((1 - α) / 2 : ℚ).den)) m

abbrev FairNoiseCubeTape (I : Type*) (α : ℚ) (m : ℕ) := I → FairNoisePairTape α m

noncomputable def fairNoiseCubeTapeLaw {I : Type*} [Fintype I] [DecidableEq I] (α : ℚ) (m : ℕ) :
    Law (FairNoiseCubeTape I α m) :=
  Law.pi (fun _ => (trialUniformLaw Bool).prod (fairBernoulliTapeLaw
    (unsignedBits ((1 - α) / 2 : ℚ).den) m))

def fairNoiseCube {I : Type*} [Fintype I] (α : ℚ) (m : ℕ)
    (tape : FairNoiseCubeTape I α m) : Option (I → Bool × Bool) :=
  fairOptionPi (fun i => fairNoisyPair α m (tape i))

theorem fairNoiseCube_expect {I : Type*} [Fintype I] [DecidableEq I] (α : ℚ)
    (hα : -1 ≤ α) (hα' : α ≤ 1) (m : ℕ) (z : I → Bool × Bool) :
    (fairNoiseCubeTapeLaw α m).expect (indicator (fun t => fairNoiseCube α m t = some z)) =
      fairRationalBernoulliSuccessMass ((1 - α) / 2) m ^ Fintype.card I *
        (cubeNoiseLaw (α : ℝ) (by exact_mod_cast hα) (by exact_mod_cast hα')).mass z := by
  classical
  have he (tape : FairNoiseCubeTape I α m) :
      indicator (fun t => fairNoiseCube α m t = some z) tape =
        ∏ i, indicator (fun t => fairNoisyPair α m t = some (z i)) (tape i) := by
    unfold fairNoiseCube
    by_cases h : ∀ i, fairNoisyPair α m (tape i) = some (z i)
    · simp [indicator, fairOptionPi_some_iff, h]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
      have hz : indicator (fun t => fairNoisyPair α m t = some (z i)) (tape i) = 0 := by simp [indicator, hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
      simp [indicator, fairOptionPi_some_iff, h]
  rw [funext he, fairNoiseCubeTapeLaw, Law.expect_pi]
  simp_rw [fairNoisyPair_mass α hα hα' m]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

abbrev FairRationalGraphTape (n s r k : ℕ) (γ : ℚ) (m : ℕ) :=
  let α := rationalCommonDNFNoise s r k γ
  let M := rationalCommonDNFGraphSamples n s r k γ
  Samples (FairNoiseCubeTape (Fin n) α m) M × Samples (FairNoiseCubeTape (Fin n) (α^2) m) M

def fairGraphSamplePair (I : Type*) [Fintype I] (α β : ℚ) (M m : ℕ)
    (tape : Samples (FairNoiseCubeTape I α m) M × Samples (FairNoiseCubeTape I β m) M) :
    Option (EnergyTape I M × EnergyTape I M) :=
  fairOptionProd (fairMapSamples (fairNoiseCube (I := I) α m) M tape.1)
    (fairMapSamples (fairNoiseCube (I := I) β m) M tape.2)

noncomputable def fairRationalGraphTapeLaw (n s r k : ℕ) (γ : ℚ) (m : ℕ) :
    Law (FairRationalGraphTape n s r k γ m) :=
  let α := rationalCommonDNFNoise s r k γ
  let M := rationalCommonDNFGraphSamples n s r k γ
  (sampleLaw (fairNoiseCubeTapeLaw (I := Fin n) α m) M).prod (sampleLaw (fairNoiseCubeTapeLaw (I := Fin n) (α^2) m) M)

theorem fairRationalGraphSamples_expect (n s r k : ℕ) (γ : ℚ) (m : ℕ)
    (z : RationalCommonDNFGraphTape n s r k γ) :
    let α := rationalCommonDNFNoise s r k γ
    let M := rationalCommonDNFGraphSamples n s r k γ
    let u := fairRationalBernoulliSuccessMass ((1 - α) / 2) m
    let v := fairRationalBernoulliSuccessMass ((1 - α^2) / 2) m
    (fairRationalGraphTapeLaw n s r k γ m).expect
        (indicator (fun t => fairGraphSamplePair (Fin n) α (α^2) M m t = some z)) =
      (u^n)^M * (v^n)^M * (rationalCommonDNFGraphLaw n s r k γ).mass z := by
  let α := rationalCommonDNFNoise s r k γ
  have hp : (0 : ℝ) < α ∧ (α : ℝ) < 1 := by
    simpa only [α, rationalCommonDNFNoise, rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget (rationalDNFDegree s r k γ)).1,
        (dnfGraphNoise_budget (rationalDNFDegree s r k γ)).2.1⟩
  have hr : 0 < α ∧ α < 1 := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have h₁ : -1 ≤ α := by linarith [hr.1]
  have h₂ : -1 ≤ α^2 := by nlinarith [sq_nonneg α]
  have h₃ : α^2 ≤ 1 := by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
  let mu₁ := cubeNoiseLaw (I := Fin n) (α : ℝ) (by exact_mod_cast h₁) (by exact_mod_cast hr.2.le)
  let mu₂ := cubeNoiseLaw (I := Fin n) ((α^2 : ℚ) : ℝ) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
  let M := rationalCommonDNFGraphSamples n s r k γ
  let u := fairRationalBernoulliSuccessMass ((1 - α) / 2) m
  let v := fairRationalBernoulliSuccessMass ((1 - α^2) / 2) m
  have hs₁ : ∀ b : Fin n → Bool × Bool, (fairNoiseCubeTapeLaw α m).expect
      (indicator (fun t => fairNoiseCube α m t = some b)) = u^n * mu₁.mass b := by
    intro b
    simpa only [Fintype.card_fin] using fairNoiseCube_expect α h₁ hr.2.le m b
  have hs₂ : ∀ b : Fin n → Bool × Bool, (fairNoiseCubeTapeLaw (α^2) m).expect
      (indicator (fun t => fairNoiseCube (α^2) m t = some b)) = v^n * mu₂.mass b := by
    intro b
    simpa only [Fintype.card_fin] using fairNoiseCube_expect (α^2) h₂ h₃ m b
  dsimp only [fairRationalGraphTapeLaw, fairGraphSamplePair]
  rw [fairOptionProd_expect, fairMapSamples_expect _ mu₁ _ _ hs₁, fairMapSamples_expect _ mu₂ _ _ hs₂]
  have he : mu₂ = cubeNoiseLaw ((α : ℝ)^2) (by nlinarith [sq_nonneg ((α : ℝ))])
      (by nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)]) := by
    apply Law.ext
    funext w
    change noisePairMass ((α^2 : ℚ) : ℝ) w = noisePairMass ((α : ℝ)^2) w
    rw [Rat.cast_pow]
  unfold rationalCommonDNFGraphLaw
  change ((u^n)^M * (sampleLaw mu₁ M).mass z.1) * ((v^n)^M * (sampleLaw mu₂ M).mass z.2) =
    (u^n)^M * (v^n)^M * ((sampleLaw mu₁ M).mass z.1 *
      (sampleLaw (cubeNoiseLaw ((α : ℝ)^2) _ _) M).mass z.2)
  rw [← he]
  ring

end LeanPapers.LowRankCuts




