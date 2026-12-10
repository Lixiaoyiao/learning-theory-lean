import LeanPapers.DirectSums.Risk.ApproxPartialCompression
import LeanPapers.DirectSums.Risk.NatarajanTraceBound

/-! Effective block reconstruction counts and the finite random-label fractional cover. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Only the distinct sample indices of a weak-learning block are recorded here. -/
def compressionBlockSupports (m k : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin k → Fin m)).image (fun code => Finset.univ.image code)

abbrev CompressionBlock (m k : ℕ) := ↥(compressionBlockSupports m k)

/-- Choose a block with the specified support. Its order and repetitions are immaterial. -/
def compressionBlockRepresentative {m k : ℕ} (S : CompressionBlock m k) : Fin k → Fin m :=
  (Finset.mem_image.mp S.property).choose

theorem compressionBlockRepresentative_support {m k : ℕ} (S : CompressionBlock m k) :
    Finset.univ.image (compressionBlockRepresentative S) = S.val :=
  (Finset.mem_image.mp S.property).choose_spec.2

def toCompressionBlock {m k : ℕ} (c : Fin k → Fin m) : CompressionBlock m k :=
  ⟨Finset.univ.image c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩

theorem compressionBlock_card_le (m k : ℕ) :
    Fintype.card (CompressionBlock m k) ≤ ∑ j ∈ Finset.range (k + 1), m.choose j := by
  have hsmall (S : CompressionBlock m k) : S.val.card ≤ k := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp S.property
    rw [← hc]
    exact Finset.card_image_le.trans (by simp)
  let f (S : CompressionBlock m k) : Σ j : Fin (k + 1), SubsequenceIndex m j.val :=
    ⟨⟨S.val.card, Nat.lt_succ_of_le (hsmall S)⟩, ⟨S.val, rfl⟩⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : Σ j : Fin (k + 1), SubsequenceIndex m j.val => z.2.val) h)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at h
  simpa only [card_subsequenceIndex, Fin.sum_univ_eq_sum_range (fun j => m.choose j)] using h

/-- Logarithmic cost of guessing both the compact sample blocks and their binary labels. -/
theorem compressionGuess_log_count_le {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (t : ℕ) :
    Real.log ((((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) * (2 : ℝ)^k) ^ (2*t)) ≤
      2 * (t : ℝ) * (k : ℝ) * (1 + Real.log (2 * ((m : ℝ) / k))) := by
  let B := (∑ j ∈ Finset.range (k + 1), m.choose j : ℕ)
  have hB : 0 < (B : ℝ) := by
    have h : 1 ≤ B := by
      simpa [B] using (Finset.single_le_sum (f := fun j : ℕ => m.choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    exact_mod_cast h
  have hlog : Real.log (B : ℝ) ≤ (k : ℝ) * (1 + Real.log ((m : ℝ) / k)) := by
    simpa [natarajanTraceBudget, B] using log_natarajanTraceBudget_le hk hkm (L := 1) (by decide)
  have hr : 0 < (m : ℝ) / k := div_pos (by exact_mod_cast hk.trans_le hkm) (by exact_mod_cast hk)
  change Real.log (((B : ℝ) * (2 : ℝ)^k) ^ (2*t)) ≤ _
  rw [Real.log_pow, Real.log_mul hB.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne', Real.log_pow,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne']
  push_cast
  have he := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (2 : ℝ) * (t : ℝ) by positivity)
  nlinarith

theorem reconstruct_from_block_support {X Y : Type*} {m k : ℕ} (A : Learner X Y k) (hA : sampleSupportInvariant A)
    (x : Fin m → X) (f : X → Y) (c : Fin k → Fin m) :
    A (fun j => (x (compressionBlockRepresentative (toCompressionBlock c) j),
      f (x (compressionBlockRepresentative (toCompressionBlock c) j)))) =
    A (fun j => (x (c j), f (x (c j)))) := by
  apply hA
  change Finset.univ.image (x ∘ compressionBlockRepresentative (toCompressionBlock c)) =
    Finset.univ.image (x ∘ c)
  rw [← Finset.image_image, ← Finset.image_image, compressionBlockRepresentative_support]
  rfl

/-! The finite random-label step. The hypothesis holds whenever empirical or population
generalization supplies a successful reconstruction for a positive fraction of input pools. -/

private def uniformLaw (A : Type*) [Fintype A] [Nonempty A] : Law A := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ => (Fintype.card A : ℝ)⁻¹, fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

/-- For every target, a successful reconstruction on a fraction `β` of input pools
becomes a fractional cover of mass at least `β/(number of codes × number of guesses)`. -/
theorem fractionalCover_of_reconstruction {S C L H : Type*} [Fintype S] [Fintype C] [Fintype L] [Fintype H]
    [Nonempty C] [Nonempty L] {Θ : Type*} (q : Law S) (decode : S → C → L → H) (good : Θ → H → Prop)
    {β : ℝ} (hβ : ∀ θ, β ≤ q.eventMass (fun s => ∃ c l, good θ (decode s c l))) :
    ∃ μ : Law H, ∀ θ, β / ((Fintype.card C : ℝ) * (Fintype.card L : ℝ)) ≤ μ.eventMass (good θ) := by
  let G := uniformLaw (C × L)
  let μ := q.mix (fun s => G.map (fun z => decode s z.1 z.2))
  let K := (Fintype.card C : ℝ) * (Fintype.card L : ℝ)
  have hK : 0 < K := by
    unfold K
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  refine ⟨μ, fun θ => ?_⟩
  have hpoint (s : S) : K⁻¹ * (@ite ℝ (∃ c l, good θ (decode s c l)) (Classical.propDecidable _) 1 0) ≤
      G.eventMass (fun z => good θ (decode s z.1 z.2)) := by
    by_cases hs : ∃ c l, good θ (decode s c l)
    · obtain ⟨c, l, hc⟩ := hs
      have hgood : ∃ c l, good θ (decode s c l) := ⟨c, l, hc⟩
      have hm := G.mass_le_eventMass (fun z => good θ (decode s z.1 z.2)) (a := (c,l)) hc
      simpa only [G, uniformLaw, Fintype.card_prod, Nat.cast_mul, K, if_pos hgood, mul_one] using hm
    · rw [if_neg hs, mul_zero]
      exact G.expect_nonneg _ (fun _ => by split <;> norm_num)
  have he := q.expect_mono hpoint
  rw [Law.expect_mul_left] at he
  have hbound := (mul_le_mul_of_nonneg_left (hβ θ) (inv_nonneg.mpr hK.le)).trans he
  rw [div_eq_inv_mul]
  apply hbound.trans_eq
  unfold μ Law.eventMass
  rw [Law.expect_mix]
  apply congrArg q.expect
  funext s
  rw [Law.expect_map]
  apply congrArg G.expect
  funext z
  by_cases hz : good θ (decode s z.1 z.2) <;> simp [Function.comp_apply, hz]

def partialPointError {X : Type*} (target : X → Option Bool) (predict : X → Bool) (x : X) : ℝ :=
  (target x).elim 0 (fun label => error (predict x) label)

/-- Error count ignores undefined labels, as in the partial disambiguation theorem. -/
def partialPoolError {X : Type*} {m : ℕ} (x : Fin m → X) (target : X → Option Bool) (predict : X → Bool) : ℝ :=
  ∑ i, partialPointError target predict (x i)

private theorem partialPoolError_eq_defined {X : Type*} {m : ℕ} (x : Fin m → X) (f : X → Option Bool) (g : X → Bool) :
    partialPoolError x f g = ∑ i : {i : Fin m // (f (x i)).isSome}, error (g (x i.val)) ((f (x i.val)).getD false) := by
  unfold partialPoolError partialPointError
  have he (i : Fin m) : (f (x i)).elim 0 (fun label => error (g (x i)) label) =
      if (f (x i)).isSome then error (g (x i)) ((f (x i)).getD false) else 0 := by cases f (x i) <;> rfl
  simp_rw [he]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun i => by simp) (fun i => error (g (x i)) ((f (x i)).getD false))

abbrev CompressionIndexCode (m k t : ℕ) := Fin (2*t) → CompressionBlock m k
abbrev CompressionLabelCode (k t : ℕ) := Fin (2*t) → Fin k → Bool

instance compressionBlock_nonempty (m k : ℕ) : Nonempty (CompressionBlock (m + 1) k) :=
  ⟨toCompressionBlock (fun _ : Fin k => (0 : Fin (m + 1)))⟩

def decodeCompression {X : Type*} {m k t : ℕ} (A : Learner X Bool k) (x : Fin m → X)
    (c : CompressionIndexCode m k t) (l : CompressionLabelCode k t) : X → Bool :=
  majorityPrediction (fun (j : Fin (2*t)) (y : X) =>
      A (fun i => (x (compressionBlockRepresentative (c j) i), l j i)) y) (fun j => j)

def trueCompressionLabels {X : Type*} {m k t : ℕ} (x : Fin m → X) (f : X → Option Bool)
    (c : CompressionIndexCode m k t) : CompressionLabelCode k t :=
  fun j i => (f (x (compressionBlockRepresentative (c j) i))).getD false

set_option maxHeartbeats 800000 in
/-- Support-indexed approximate compression with the actual labels as the decoder input. -/
theorem exists_effectivePartialCompression {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d k : ℕ} (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3) (t : ℕ) :
    ∃ A : Learner X Bool k, ∀ {m : ℕ} (x : Fin (m + 1) → X) (f : X → Option Bool), f ∈ F →
      ∃ c : CompressionIndexCode (m + 1) k t,
        partialPoolError x f (decodeCompression A x c (trueCompressionLabels x f c)) ≤ ((m : ℝ) + 1) * (8 / 9 : ℝ) ^ t := by
  obtain ⟨A, hInv, hA⟩ := exists_partialVC_approximateCompression_invariant hF hk t
  refine ⟨A, fun {m} x f hf => ?_⟩
  let I := {i : Fin (m + 1) // (f (x i)).isSome}
  have hrec : ∃ c : CompressionIndexCode (m + 1) k t,
      partialPoolError x f (decodeCompression A x c (trueCompressionLabels x f c)) ≤ ((m : ℝ) + 1) * (8 / 9 : ℝ) ^ t := by
    by_cases hI : Nonempty I
    · letI : Nonempty I := hI
      obtain ⟨a, ha⟩ := hA (fun i : I => x i.val) f hf (fun i => i.property)
      let c (j : Fin (2*t)) := toCompressionBlock (fun i => (a j i).val)
      let l := trueCompressionLabels x f c
      have he (j : Fin (2*t)) (z : X) : A (fun i => (x (compressionBlockRepresentative (c j) i), l j i)) z =
          A (fun i => (x (a j i).val, (f (x (a j i).val)).getD false)) z :=
        congrFun (reconstruct_from_block_support A hInv x (fun y => (f y).getD false) (fun i => (a j i).val)) z
      refine ⟨c, ?_⟩
      rw [partialPoolError_eq_defined]
      change (∑ i : I, error (decodeCompression A x c l (x i.val)) ((f (x i.val)).getD false)) ≤ _
      simp_rw [decodeCompression, majorityPrediction, he]
      have hcard : (Fintype.card I : ℝ) ≤ (m : ℝ) + 1 := by
        have h := Fintype.card_subtype_le (fun i : Fin (m + 1) => (f (x i)).isSome)
        simp only [Fintype.card_fin] at h
        exact_mod_cast h
      apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (8 / 9 : ℝ)^t))
      simpa only [majorityPrediction] using ha
    · let c (j : Fin (2*t)) := toCompressionBlock (fun _ : Fin k => (0 : Fin (m + 1)))
      have hnone (i : Fin (m + 1)) : f (x i) = none := by
        cases he : f (x i) with
        | none => rfl
        | some _ => exact (hI ⟨⟨i, by simp [he]⟩⟩).elim
      refine ⟨c, ?_⟩
      unfold partialPoolError partialPointError
      simp only [hnone, Option.elim_none, Finset.sum_const_zero]
      positivity
  exact hrec

set_option maxHeartbeats 800000 in
/-- On a fixed indexed pool the compressed hypotheses, with uniformly guessed
binary labels, give a fractional cover with the effective reconstruction count. -/
theorem exists_indexedPool_fractionalCover {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d k m : ℕ} (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3)
    (x : Fin (m + 1) → X) (t : ℕ) :
    ∃ μ : Law (X → Bool), ∀ f ∈ F,
      1 / ((((∑ j ∈ Finset.range (k + 1), (m + 1).choose j : ℕ) : ℝ) * (2 : ℝ)^k) ^ (2*t)) ≤
        μ.eventMass (fun g => partialPoolError x f g ≤ ((m : ℝ) + 1) * (8 / 9 : ℝ) ^ t) := by
  obtain ⟨A, hA⟩ := exists_effectivePartialCompression hF hk t
  let C := CompressionIndexCode (m + 1) k t
  let L := CompressionLabelCode k t
  let decode (_ : Unit) (c : C) (l : L) := decodeCompression A x c l
  let Θ := {f : X → Option Bool // f ∈ F}
  let good (θ : Θ) (g : X → Bool) := partialPoolError x θ.val g ≤ ((m : ℝ) + 1) * (8 / 9 : ℝ) ^ t
  have hrec (θ : Θ) : ∃ c l, good θ (decode () c l) := by
    obtain ⟨c,hc⟩ := hA x θ.val θ.property
    exact ⟨c, trueCompressionLabels x θ.val c, hc⟩
  have hβ (θ : Θ) : (1 : ℝ) ≤ (Law.point ()).eventMass (fun u => ∃ c l, good θ (decode u c l)) := by
    unfold Law.eventMass
    rw [Law.expect_point, if_pos (hrec θ)]
  obtain ⟨μ, hμ⟩ := fractionalCover_of_reconstruction (Law.point ()) decode good hβ
  refine ⟨μ, fun f hf => ?_⟩
  let B : ℕ := ∑ j ∈ Finset.range (k + 1), (m + 1).choose j
  have hC : Fintype.card C ≤ B ^ (2*t) := by
    unfold C CompressionIndexCode
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (compressionBlock_card_le (m + 1) k) _
  have hL : Fintype.card L = (2 ^ k) ^ (2*t) := by simp [L, CompressionLabelCode]
  have hD : (Fintype.card C : ℝ) * (Fintype.card L : ℝ) ≤ ((B : ℝ) * (2 : ℝ)^k) ^ (2*t) := by
    rw [mul_pow]
    exact_mod_cast (Nat.mul_le_mul hC hL.le)
  have hpos : 0 < (Fintype.card C : ℝ) * (Fintype.card L : ℝ) := by
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  exact (div_le_div_of_nonneg_left (by norm_num) hpos hD).trans (hμ ⟨f, hf⟩)

end LeanPapers.DirectSums.Risk
