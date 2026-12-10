import LeanPapers.DirectSums.Risk.FiniteSentinelLabels

/-! An excluded label can be ignored at prediction time with the sharp finite agnostic rate. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

open SentinelLabels

set_option maxHeartbeats 1600000 in
/-- All predictions avoid the excluded label, even though the training and test
laws may assign it arbitrary mass. Independent dummy tags are removed by the
finite deterministic reserve simulation. -/
theorem exists_deterministic_sentinel_agnosticUpper {U V : Type*} [Fintype U] [Fintype V]
    {F : Set (U → V)} (hF : F.Nonempty) (zero : V) (fallback : U → V)
    (hFallback : ∀ u, fallback u ≠ zero) (hAvoid : ∀ f ∈ F, ∀ u, f u ≠ zero)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost F 1 d) (hN : natarajanAtMost F v)
    (hv : 0 < v) (hn : 0 < n) (reserve K : ℕ) :
    ∃ A : Learner U V ((reserve+1)+n), (∀ s u, A s u ≠ zero) ∧
      ∀ p : Law (U × V), agnosticExcess F p A ≤
        finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) +
          ((K : ℝ)+1)⁻¹ + 2/((reserve : ℝ)+1) := by
  letI : Nonempty V := ⟨zero⟩
  let e : V ↪ V ⊕ Fin (K+1) := ⟨Sum.inl,Sum.inl_injective⟩
  let G := relabel F e
  obtain ⟨B,hB⟩ := exists_deterministic_logFree_agnosticUpper (show G.Nonempty from hF.image _)
    hd (ds_atMost_relabel e hD) (natarajan_atMost_relabel e hN) hv hn
  let prior := tagPrior K
  let seeds := Law.pi (fun _ : Fin n => prior)
  let predictor (s : LabeledSample U V n) (t : Fin n → Fin (K+1)) :=
    B (fun i => tagged zero K (s i,t i))
  let guess (s : LabeledSample U V n) (t : Fin n → Fin (K+1)) (u : U) :=
    untag zero fallback u (predictor s t u)
  let R : RandomizedLearner (U×Bool) V n := fun s u =>
    if u.2 then
      seeds.map (fun t => guess (fun i => ((s i).1.1,(s i).2)) t u.1)
    else Law.point zero
  obtain ⟨D,hD'⟩ := exists_deterministic_of_randomized R reserve
  let A : Learner U V ((reserve+1)+n) := fun s u =>
    repair zero fallback u (D (fun i => reserveRow zero (s i)) (u,true))
  refine ⟨A,fun s u => repair_ne zero fallback hFallback u _,fun p => ?_⟩
  let pt := (p.prod prior).map (tagged zero K)
  let pr := p.map (reserveRow zero)
  let P := Law.pi (fun _ : Fin n => p)
  let reject (z : U×V) := if z.2 = zero then (1 : ℝ) else 0
  let flagPath (s : LabeledSample U V n) := fun i => reserveRow zero (s i)
  let lossR (s : LabeledSample U V n) (z : U×V) :=
    (R (flagPath s) (reserveRow zero z).1).expect (fun a => error a z.2)
  let tagLoss (s : LabeledSample U V n) (t : Fin n → Fin (K+1)) (z : U×V) :=
    prior.expect (fun k => error (predictor s t z.1) (tagged zero K (z,k)).2)
  have hGuess (s : LabeledSample U V n) (t : Fin n → Fin (K+1)) (u : U) : guess s t u ≠ zero := by
    unfold guess untag
    cases predictor s t u
    · exact repair_ne zero fallback hFallback _ _
    · exact hFallback u
  have hCost (s : LabeledSample U V n) (z : U × V) :
      lossR s z + reject z = seeds.expect (fun t => error (guess s t z.1) z.2) := by
    by_cases hz : z.2 = zero
    · have hOne : (fun t => error (guess s t z.1) z.2) = fun _ => (1 : ℝ) := by
        funext t
        simp [error,hz,hGuess s t z.1]
      rw [hOne, Law.expect_const]
      simp [lossR,flagPath,reserveRow,R,reject,hz,error]
    · simp [lossR,flagPath,reserveRow,R,reject,hz,Function.comp_def]
  have hCostLe (s : LabeledSample U V n) (z : U × V) :
      lossR s z + reject z ≤ seeds.expect (fun t => tagLoss s t z) + ((K : ℝ)+1)⁻¹ := by
    rw [hCost,← Law.expect_const seeds (((K : ℝ)+1)⁻¹),← Law.expect_add]
    exact seeds.expect_mono (fun t => untag_error_le zero fallback z (predictor s t z.1))
  have hRand : 1-randomizedAccuracy pr R = P.expect (fun s => p.expect (lossR s)) := by
    calc
      _ = (Law.pi (fun _ : Fin n => pr)).expect (fun s => pr.expect (fun z => 1-(R s z.1).mass z.2)) := by
        simp only [randomizedAccuracy,Law.expect_sub,Law.expect_const]
      _ = _ := by
        simp_rw [← expect_error]
        change (Law.pi (fun _ : Fin n => p.map (reserveRow zero))).expect
          (fun s => (p.map (reserveRow zero)).expect (fun z => (R s z.1).expect (fun a => error a z.2))) = _
        rw [← Law.map_pi,Law.expect_map]
        simp only [Law.expect_map,Function.comp_def,lossR,flagPath,reserveRow,P]
  have hTag : expectedLoss pt B =
      P.expect (fun s => p.expect (fun z => seeds.expect (fun t => tagLoss s t z))) := by
    unfold expectedLoss populationLoss
    change (Law.pi (fun _ : Fin n => (p.prod prior).map (tagged zero K))).expect
      (fun s => ((p.prod prior).map (tagged zero K)).expect (fun z => error (B s z.1) z.2)) = _
    rw [← Law.map_pi,Law.expect_map,expect_iid_pairs]
    apply congrArg P.expect
    funext s
    simp only [Law.expect_map,Function.comp_def,expect_product,tagLoss,predictor]
    exact Law.expect_comm seeds p _
  have hMix : 1-randomizedAccuracy pr R + p.expect reject ≤ expectedLoss pt B + ((K : ℝ)+1)⁻¹ := by
    rw [hRand,hTag]
    have h := P.expect_mono (fun s => p.expect_mono (hCostLe s))
    simp only [Law.expect_add,Law.expect_const] at h
    simpa only [Law.expect_add,Law.expect_const] using h
  have hReal : expectedLoss p A ≤ expectedLoss pr D+p.expect reject := by
    let Pfull := Law.pi (fun _ : Fin ((reserve+1)+n) => p)
    have he : expectedLoss pr D = Pfull.expect (fun s =>
        p.expect (fun z => error (D (fun i => reserveRow zero (s i)) (reserveRow zero z).1) z.2)) := by
      unfold expectedLoss populationLoss pr
      rw [← Law.map_pi,Law.expect_map]
      simp [Pfull,Function.comp_def,reserveRow]
    rw [he]
    have h := Pfull.expect_mono (fun s => p.expect_mono (fun z => show
        error (A s z.1) z.2 ≤
        error (D (fun i => reserveRow zero (s i)) (reserveRow zero z).1) z.2 + reject z from by
      by_cases hz : z.2 = zero
      · simp only [reject,if_pos hz]
        exact (error_le_one _ _).trans (le_add_of_nonneg_left (error_nonneg _ _))
      · simpa [A,reserveRow,reject,hz] using
          repair_error_le zero fallback z.1 (D (fun i => reserveRow zero (s i)) (z.1,true)) z.2 hz))
    simp only [Law.expect_add,Law.expect_const] at h
    exact h
  have hPop (f : U → V) (hf : f ∈ F) : populationLoss pt (e ∘ f) = populationLoss p f := by
    unfold populationLoss pt
    rw [Law.expect_map,expect_product]
    apply congrArg p.expect
    funext z
    rw [← Law.expect_const prior (error (f z.1) z.2)]
    apply congrArg prior.expect
    funext k
    exact tagged_comparator_eq zero f (hAvoid f hf) z k
  have hClass : populationLoss pt '' G = populationLoss p '' F := by
    ext r
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact ⟨f,hf,(hPop f hf).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨e ∘ f,⟨f,hf,rfl⟩,hPop f hf⟩
  have he := hD' pr
  have hb := hB pt
  unfold agnosticExcess at hb ⊢
  change _ - sInf (populationLoss pt '' G) ≤ _ at hb
  rw [hClass] at hb
  linarith

end LeanPapers.DirectSums.Risk
