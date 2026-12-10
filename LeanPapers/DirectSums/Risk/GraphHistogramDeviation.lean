import LeanPapers.DirectSums.Graph
import LeanPapers.DirectSums.Risk.PAC

/-! A graph-shattered set realizes every loss mask of its empirical histogram. -/

namespace LeanPapers.DirectSums.Risk

open scoped BigOperators Classical
noncomputable section

def graphUniformLaw (m : ℕ) (hm : 0 < m) : Law (Fin m) where
  mass _ := 1/(m:ℝ)
  mass_nonneg _ := by positivity
  sum_mass := by
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [h, nsmul_eq_mul]

def histogramCount {n m : ℕ} (t : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j, if t j = i then 1 else 0

def histogramRate {n m : ℕ} (t : Fin n → Fin m) (i : Fin m) : ℝ := histogramCount t i/(n:ℝ)

theorem histogramCount_mul_sum {n m : ℕ} (t : Fin n → Fin m) (v : Fin m → ℝ) :
    (∑ i, histogramCount t i*v i) = ∑ j, v (t j) := by
  unfold histogramCount
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem histogramRate_sum {n m : ℕ} (hn : 0 < n) (t : Fin n → Fin m) :
    (∑ i, histogramRate t i) = 1 := by
  have h : ∑ i, histogramCount t i = (n:ℝ) := by
    simpa [nsmul_eq_mul] using histogramCount_mul_sum t (fun _ => 1)
  unfold histogramRate
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,h,mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

private theorem empiricalLoss_map_eq {X Y : Type*} {n m : ℕ} (z : Fin m → X × Y)
    (t : Fin n → Fin m) (f : X → Y) :
    empiricalLoss (z ∘ t) f = ∑ i, histogramRate t i*error (f (z i).1) (z i).2 := by
  unfold empiricalLoss histogramRate
  have he (i : Fin m) : histogramCount t i/(n:ℝ)*error (f (z i).1) (z i).2 =
      (histogramCount t i*error (f (z i).1) (z i).2)/(n:ℝ) := by ring
  simp_rw [he]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,histogramCount_mul_sum]
  rfl

private theorem populationLoss_map_eq {X Y : Type*} [Fintype X] [Fintype Y] {m : ℕ} (hm : 0 < m)
    (z : Fin m → X × Y) (f : X → Y) :
    populationLoss ((graphUniformLaw m hm).map z) f = ∑ i, (1/(m:ℝ))*error (f (z i).1) (z i).2 := by
  rw [populationLoss,Law.expect_map]
  rfl

theorem deviation_le_one {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ} (hn : 0 < n)
    (p : Law (X × Y)) (s : LabeledSample X Y n) (f : X → Y) :
    |empiricalLoss s f-populationLoss p f| ≤ 1 := by
  have hp₀ : 0 ≤ populationLoss p f := p.expect_nonneg _ (fun _ => error_nonneg _ _)
  have hp₁ : populationLoss p f ≤ 1 := p.expect_le_one _ (fun _ => error_le_one _ _)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he₀ : 0 ≤ empiricalLoss s f := div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) hn'.le
  have he₁ : empiricalLoss s f ≤ 1 := by
    apply (div_le_one₀ hn').mpr
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
      _ = _ := by simp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem graphUniform_histogram_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {F : Set (X → Y)} {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x : Fin d → X}
    (hx : GraphShatters F x) :
    (Law.pi (fun _ : Fin n => graphUniformLaw d hd)).expect
      (fun t => (∑ i, |histogramRate t i-1/(d:ℝ)|)/2) ≤ uniformDeviation F n := by
  obtain ⟨y,hy⟩ := hx
  let z (i : Fin d) := (x i,y i)
  let q := graphUniformLaw d hd
  let p := q.map z
  unfold uniformDeviation
  have hbound : BddAbove (Set.range fun p : Law (X × Y) =>
      (Law.pi (fun _ : Fin n => p)).expect (fun s =>
        sSup ((fun f => |empiricalLoss s f-populationLoss p f|) '' F))) := by
    refine ⟨1,?_⟩
    rintro _ ⟨p,rfl⟩
    apply Law.expect_le_one
    intro s
    have hF : F.Nonempty := ⟨_,(hy (fun _ => true)).choose_spec.1⟩
    apply csSup_le (hF.image _)
    rintro _ ⟨f,_,rfl⟩
    exact deviation_le_one hn p s f
  refine le_trans ?_ (le_csSup hbound ⟨p,rfl⟩)
  dsimp only
  rw [show (Law.pi fun _ : Fin n => p) = (Law.pi fun _ : Fin n => q).map (fun t j => z (t j)) from
    (Law.map_pi (fun _ : Fin n => q) (fun _ : Fin n => z)).symm, Law.expect_map]
  apply Law.expect_mono
  intro t
  let a (i : Fin d) := histogramRate t i-1/(d:ℝ)
  let b (i : Fin d) := decide (a i < 0)
  obtain ⟨f,hf,hfb⟩ := hy b
  have hde : empiricalLoss (z ∘ t) f-populationLoss p f = ∑ i, max (a i) 0 := by
    rw [empiricalLoss_map_eq _ _ _,populationLoss_map_eq hd]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    change a i*error (f (x i)) (y i) = max (a i) 0
    by_cases hh : a i < 0
    · have he := (hfb i).mpr (by simp [b,hh])
      simp [error,he,max_eq_right hh.le]
    · have he : f (x i) ≠ y i := fun he => by
        have := (hfb i).mp he
        simp [b,hh] at this
      simp [error,he,max_eq_left (le_of_not_gt hh)]
  have ha : ∑ i, a i = 0 := by
    unfold a
    rw [Finset.sum_sub_distrib,histogramRate_sum hn]
    have hD : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [nsmul_eq_mul,hD]
  have hh (i) : |a i|+a i = 2*max (a i) 0 := by
    rcases le_total (a i) 0 with h | h
    · rw [abs_of_nonpos h,max_eq_right h]; ring
    · rw [abs_of_nonneg h,max_eq_left h]; ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun i _ => hh i)
  rw [Finset.sum_add_distrib,ha,add_zero,← Finset.mul_sum] at hsum
  have he : (∑ i, |a i|)/2 = ∑ i, max (a i) 0 := by linarith
  change (∑ i, |a i|)/2 ≤ _
  rw [he,← hde]
  refine (le_abs_self _).trans (le_csSup ⟨1,?_⟩ (Set.mem_image_of_mem _ hf))
  rintro _ ⟨g,_,rfl⟩
  exact deviation_le_one hn p (z ∘ t) g

theorem histogramDeviation_unseen_lower {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (t : Fin n → Fin d) :
    1-(n:ℝ)/d ≤ (∑ i, |histogramRate t i-1/(d:ℝ)|)/2 := by
  let seen := Finset.univ.image t
  let miss := Finset.univ \ seen
  let a (i : Fin d) := 1/(d:ℝ)-histogramRate t i
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : ∑ i, a i = 0 := by
    unfold a
    rw [Finset.sum_sub_distrib,histogramRate_sum hn]
    simp [nsmul_eq_mul,hd'.ne']
  have he (i : Fin d) : |a i|+a i = 2*max (a i) 0 := by
    rcases le_total (a i) 0 with h | h
    · rw [abs_of_nonpos h,max_eq_right h]; ring
    · rw [abs_of_nonneg h,max_eq_left h]; ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib,ha,add_zero,← Finset.mul_sum] at hsum
  have hA : (∑ i, |histogramRate t i-1/(d:ℝ)|)/2 = ∑ i, max (a i) 0 := by
    have hh (i : Fin d) : |histogramRate t i-1/(d:ℝ)| = |a i| := by unfold a; rw [abs_sub_comm]
    simp_rw [hh]
    linarith
  rw [hA]
  have hcard : ((((miss.card+seen.card):ℕ):ℝ)) = (d:ℝ) := by
    have h : miss.card+seen.card = d := by
      unfold miss
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ seen),Finset.card_univ,Fintype.card_fin]
    exact_mod_cast h
  have hseen : (seen.card:ℝ) ≤ n := by
    have h : seen.card ≤ n := Finset.card_image_le.trans_eq (by simp)
    exact_mod_cast h
  have hmissing (i : Fin d) (hi : i ∈ miss) : max (a i) 0 = 1/(d:ℝ) := by
    have hne (j : Fin n) : t j ≠ i := fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)
    have hz : histogramCount t i = 0 := by simp [histogramCount,hne]
    simp [a,histogramRate,hz]
  calc
    _ ≤ (miss.card:ℝ)/d := by
      rw [sub_le_iff_le_add,← add_div]
      apply (one_le_div₀ hd').mpr
      push_cast at hcard
      linarith
    _ = ∑ i ∈ miss, max (a i) 0 := by
      rw [Finset.sum_congr rfl hmissing]
      simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)

theorem uniformDeviation_graph_unseen_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {F : Set (X → Y)} {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x : Fin d → X}
    (hx : GraphShatters F x) : 1-(n:ℝ)/d ≤ uniformDeviation F n := by
  have h := (Law.pi (fun _ : Fin n => graphUniformLaw d hd)).expect_mono
    (f := fun _ => 1-(n:ℝ)/d) (histogramDeviation_unseen_lower hn hd)
  rw [Law.expect_const] at h
  exact h.trans (graphUniform_histogram_lower hn hd hx)

end
end LeanPapers.DirectSums.Risk
