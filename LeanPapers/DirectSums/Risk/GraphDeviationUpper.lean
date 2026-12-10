import LeanPapers.DirectSums.Risk.GraphLossCover
import LeanPapers.DirectSums.Risk.RademacherChaining

/-! The log-free positive graph-dimension upper bound for finite iid uniform deviation. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem bitReal_booleanLoss {X Y : Type*} (f : X → Y) (z : X × Y) :
    bitReal (booleanLoss f z) = error (f z.1) z.2 := by
  by_cases h : f z.1 = z.2 <;> simp [bitReal,booleanLoss,error,h]

private def uniformEmpiricalCoordinates {n : ℕ} (hn : 0 < n) : Law (Fin n) where
  mass _ := (n : ℝ)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ h]

private theorem uniformEmpiricalCoordinates_expect {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (uniformEmpiricalCoordinates hn).expect f = (∑ i,f i)/(n : ℝ) := by
  change (∑ i,(n : ℝ)⁻¹*f i) = _
  rw [← Finset.mul_sum,div_eq_inv_mul]

set_option maxHeartbeats 800000 in
private theorem graph_signed_max_empirical_le {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} [Fintype ↥H] [Nonempty ↥H] {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : HasGraphDim H d)
    (x : Fin n → X × Y) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => finiteScoreMax
      (fun g : ↥H × Bool => signedSum (signedBinaryWord g.2 (fun i => booleanLoss g.1.val (x i))) s)) ≤
      finiteRademacherChainConstant*Real.sqrt ((d : ℝ)*n) := by
  let p := (uniformEmpiricalCoordinates hn).map x
  let A (j : ℕ) : Finset (X × Y → Bool) := (graphLoss_dyadic_cover hd h p j).choose
  have hcard (j : ℕ) : ((A j).card : ℝ) ≤ Real.exp (8192*(d : ℝ)*((j : ℝ)+2)^2) :=
    (graphLoss_dyadic_cover hd h p j).choose_spec.1
  have hrep (j : ℕ) (f : ↥H) : ∃ a ∈ A j,
      p.expect (fun z => error (a z) (booleanLoss f.val z)) ≤ (1/2 : ℝ)^j :=
    (graphLoss_dyadic_cover hd h p j).choose_spec.2 f.val f.property
  let a (j : ℕ) (f : ↥H) : X × Y → Bool := (hrep j f).choose
  have hamem (j : ℕ) (f : ↥H) : a j f ∈ A j := (hrep j f).choose_spec.1
  have haerr (j : ℕ) (f : ↥H) : p.expect (fun z => error (a j f z) (booleanLoss f.val z)) ≤ (1/2 : ℝ)^j :=
    (hrep j f).choose_spec.2
  let toWord (g : X × Y → Bool) := g ∘ x
  let C (j : ℕ) := (A j).image toWord
  let rep (j : ℕ) (f : ↥H) : ↥(C j) := ⟨toWord (a j f),Finset.mem_image_of_mem _ (hamem j f)⟩
  refine expected_binary_signed_max_le_of_dyadic_covers (Θ := ↥H) hd hn (fun g i => booleanLoss g.val (x i)) C rep ?_ ?_
  · intro j
    have hc : (C j).card ≤ (A j).card := Finset.card_image_le
    exact (Nat.cast_le.mpr hc).trans (hcard j)
  · intro j f
    have he := haerr j f
    unfold p at he
    rw [Law.expect_map] at he
    change (uniformEmpiricalCoordinates hn).expect (fun i => error (a j f (x i)) (booleanLoss f.val (x i))) ≤ _ at he
    rw [uniformEmpiricalCoordinates_expect] at he
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change (∑ i,error (a j f (x i)) (booleanLoss f.val (x i))) ≤ _
    exact ((div_le_iff₀ hn').mp he).trans_eq (mul_comm _ _)

/-- Uniform expected deviation of an actual finite labeled law is log-free. -/
theorem expected_graph_uniformDeviation_upper {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d : ℕ} (hd : 0 < d) (h : HasGraphDim H d)
    (p : Law (X × Y)) (n : ℕ) :
    (Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => sSup ((fun f => |empiricalLoss s f-populationLoss p f|) '' H)) ≤
      2*finiteRademacherChainConstant * Real.sqrt ((d : ℝ)/((n : ℝ)+1)) := by
  have hH : H.Nonempty := by
    obtain ⟨x,y,hreal⟩ := h.1
    obtain ⟨f,hf,_⟩ := hreal (fun _ => false)
    exact ⟨f,hf⟩
  letI : Nonempty ↥H := ⟨⟨hH.choose,hH.choose_spec⟩⟩
  let z (g : ↥H × Bool) (a : X × Y) := rademacherSign g.2 * bitReal (booleanLoss g.1.val a)
  let Q := Law.pi (fun _ : Fin (n+1) => p)
  let m := (n : ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  let B := finiteRademacherChainConstant * Real.sqrt ((d : ℝ)*m)
  let ds (s : Fin (n+1) → X × Y) (g : ↥H × Bool) := m * p.expect (z g) - ∑ i, z g (s i)
  have hsym : Q.expect (fun s => finiteScoreMax (ds s)) ≤ 2*B := by
    apply finite_rademacher_symmetrization p z B
    intro a
    have he := graph_signed_max_empirical_le hd (Nat.succ_pos n) h a
    change (Law.pi (fun _ : Fin (n+1) => fairBit)).expect (fun s => finiteScoreMax (fun g : ↥H × Bool => signedSum (fun i => z g (a i)) s)) ≤ B
    simpa only [B,m,Nat.cast_succ] using he
  have hpoint (s : Fin (n+1) → X × Y) :
      sSup ((fun f => |empiricalLoss s f-populationLoss p f|) '' H) ≤ m⁻¹*finiteScoreMax (ds s) := by
    apply csSup_le (hH.image _)
    rintro _ ⟨f,hf,rfl⟩
    let c := m*populationLoss p f - ∑ i, error (f (s i).1) (s i).2
    have he (b : Bool) : ds s (⟨f,hf⟩,b) = rademacherSign b*c := by
      unfold ds z c populationLoss
      simp only [bitReal_booleanLoss,Law.expect_mul_left,← Finset.mul_sum]
      ring
    have hAbs : |c| ≤ finiteScoreMax (ds s) := by
      by_cases hc : 0 ≤ c
      · rw [abs_of_nonneg hc]
        have h₀ := le_finiteScoreMax (ds s) (⟨f,hf⟩,true)
        rw [he] at h₀
        change 1*c ≤ finiteScoreMax (ds s) at h₀
        simpa only [one_mul] using h₀
      · rw [abs_of_neg (lt_of_not_ge hc)]
        have h₀ := le_finiteScoreMax (ds s) (⟨f,hf⟩,false)
        rw [he] at h₀
        change (-1)*c ≤ finiteScoreMax (ds s) at h₀
        simpa only [neg_one_mul] using h₀
    have hu : empiricalLoss s f-populationLoss p f = -c/m := by
      unfold c empiricalLoss
      rw [Nat.cast_succ]
      change (∑ i, error (f (s i).1) (s i).2)/m - populationLoss p f = _
      field_simp
      ring
    change |empiricalLoss s f-populationLoss p f| ≤ _
    rw [hu,abs_div,abs_neg,abs_of_pos hm,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hAbs (by positivity)
  have he := Q.expect_mono hpoint
  rw [Law.expect_mul_left] at he
  apply (he.trans (mul_le_mul_of_nonneg_left hsym (by positivity))).trans_eq
  have hd₀ : 0 ≤ (d : ℝ) := by positivity
  have hs : m⁻¹*Real.sqrt ((d : ℝ)*m) = Real.sqrt ((d : ℝ)/m) := by
    rw [Real.sqrt_div hd₀,Real.sqrt_mul hd₀]
    field_simp
    rw [Real.sq_sqrt hm.le]
  unfold B
  change m⁻¹*(2*(finiteRademacherChainConstant*Real.sqrt ((d : ℝ)*m))) = 2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/m)
  rw [← hs]
  ring

/-- The main positive-dimensional finite upper bound in Theorem 4.1. -/
theorem uniformDeviation_logFree_upper {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (h : HasGraphDim H d) (hn : 0 < n) :
    uniformDeviation H n ≤ 2*finiteRademacherChainConstant * min 1 (Real.sqrt ((d : ℝ)/(n : ℝ))) := by
  have hH : H.Nonempty := by
    obtain ⟨x,y,hreal⟩ := h.1
    obtain ⟨f,hf,_⟩ := hreal (fun _ => false)
    exact ⟨f,hf⟩
  have hXY : Nonempty (Law (X×Y)) := by
    obtain ⟨x,y,_⟩ := h.1
    let i : Fin d := ⟨0,hd⟩
    exact ⟨Law.point (x i,y i)⟩
  letI := hXY
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold uniformDeviation
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  have he := expected_graph_uniformDeviation_upper hd h p k
  rw [Nat.cast_succ]
  by_cases hs : Real.sqrt ((d : ℝ)/((k : ℝ)+1)) ≤ 1
  · rwa [min_eq_right hs]
  · rw [min_eq_left (le_of_not_ge hs),mul_one]
    have hA : (Law.pi (fun _ : Fin (k+1) => p)).expect (fun s => sSup ((fun f => |empiricalLoss s f-populationLoss p f|) '' H)) ≤ 1 := by
      apply (Law.pi _).expect_le_one
      intro s
      apply csSup_le (hH.image _)
      rintro _ ⟨f,_,rfl⟩
      have hm : 0 < (k : ℝ)+1 := by positivity
      have hP₀ : 0 ≤ populationLoss p f := p.expect_nonneg _ (fun _ => error_nonneg _ _)
      have hP₁ : populationLoss p f ≤ 1 := p.expect_le_one _ (fun _ => error_le_one _ _)
      have hE₀ : 0 ≤ empiricalLoss s f := div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) (by positivity)
      have hE₁ : empiricalLoss s f ≤ 1 := by
        unfold empiricalLoss
        apply (div_le_one₀ (by positivity)).mpr
        calc
          _ ≤ ∑ _i : Fin (k+1), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
          _ = _ := by simp [nsmul_eq_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hA.trans (by linarith [one_le_finiteRademacherChainConstant])

end LeanPapers.DirectSums.Risk
