import LeanPapers.DirectSums.Risk.GraphHistogramDeviation
import LeanPapers.DirectSums.Risk.SingletonUniformDeviation

/-! The graph-dimension lower bound for finite discrete uniform convergence. -/

namespace LeanPapers.DirectSums.Risk

open scoped BigOperators Classical
noncomputable section

private theorem graphUniform_eventMass {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (graphUniformLaw d hd).eventMass (· = i) = 1/(d:ℝ) := by
  simp [Law.eventMass,Law.expect,graphUniformLaw,mul_ite]

private theorem expect_mul_right' {Z : Type*} [Fintype Z] (p : Law Z) (f : Z → ℝ) (c : ℝ) :
    p.expect (fun z => f z*c) = p.expect f*c := by
  simp only [Law.expect,Finset.sum_mul,mul_assoc]

theorem uniformDeviation_graph_lower_large_sample {X Y : Type*} [Fintype X] [Fintype Y]
    {F : Set (X → Y)} {n d : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) {x : Fin d → X}
    (hx : GraphShatters F x) : (1/32:ℝ)*Real.sqrt ((d:ℝ)/n) ≤ uniformDeviation F n := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (d:ℝ) ≤ n := by exact_mod_cast hn
  have hdp : 0 < (d:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  let q := graphUniformLaw d (by omega)
  let P := Law.pi (fun _ : Fin n => q)
  let p : ℝ := 1/(d:ℝ)
  let u := (n:ℝ)*(p*(1-p))
  have hp₀ : 0 < p := one_div_pos.mpr hdp
  have hp₁ : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hd'
  have hp₂ : 1 ≤ (n:ℝ)*p := by
    unfold p
    rw [mul_one_div]
    exact (one_le_div₀ hdp).mpr hn'
  have hu : (1/4:ℝ) ≤ u := by
    unfold u
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₂) (show 0 ≤ 1-p by linarith)]
  have hpoint (i : Fin d) : Real.sqrt u/8/(n:ℝ) ≤
      P.expect (fun t => |histogramRate t i-p|) := by
    have he : q.eventMass (· = i) = p := graphUniform_eventMass _ _
    have h := iid_indicator_absDeviation_lower q (· = i) n (by rw [he]; exact hu)
    rw [he] at h
    have hh (t : Fin n → Fin d) :
        (∑ j, @ite ℝ (t j = i) (Classical.propDecidable _) 1 0) = histogramCount t i := by
      unfold histogramCount
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : t j = i <;> simp [h]
    have hc : Real.sqrt u/8 ≤ P.expect (fun t => |histogramCount t i-(n:ℝ)*p|) := by
      simpa only [hh] using h
    have hEq (t : Fin n → Fin d) : |histogramCount t i-(n:ℝ)*p|/(n:ℝ) = |histogramRate t i-p| := by
      rw [histogramRate,← abs_of_pos hnp,← abs_div,abs_of_pos hnp]
      congr 1
      field_simp
    have hg := div_le_div_of_nonneg_right hc hnp.le
    rw [div_eq_mul_inv (P.expect _),← expect_mul_right'] at hg
    simpa only [← div_eq_mul_inv,hEq] using hg
  have hcombine : (d:ℝ)*(Real.sqrt u/8/(n:ℝ))/2 ≤
      P.expect (fun t => (∑ i, |histogramRate t i-p|)/2) := by
    simp_rw [div_eq_mul_inv]
    rw [expect_mul_right',Law.expect_sum]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hpoint i)
    simpa [div_eq_mul_inv,nsmul_eq_mul] using hall
  have hSquare : (((d:ℝ)/n)^2)*u = ((d:ℝ)/n)*(1-p) := by
    unfold u p
    field_simp [hdp.ne',hnp.ne']
  have hroot : Real.sqrt ((d:ℝ)/n)/2 ≤ ((d:ℝ)/n)*Real.sqrt u := by
    have hsu : 0 ≤ u := by linarith
    have hq : 0 ≤ (d:ℝ)/n := by positivity
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,Real.sq_sqrt hq,mul_pow,Real.sq_sqrt hsu,hSquare]
    have hp₃ : 1/4 ≤ 1-p := by linarith
    norm_num only [show (2:ℝ)^2 = 4 by norm_num]
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_left hp₃ hq
  have hb : (1/32:ℝ)*Real.sqrt ((d:ℝ)/n) ≤ (d:ℝ)*(Real.sqrt u/8/(n:ℝ))/2 := by
    calc
      _ = (1/16:ℝ)*(Real.sqrt ((d:ℝ)/n)/2) := by ring
      _ ≤ (1/16:ℝ)*(((d:ℝ)/n)*Real.sqrt u) := mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ = _ := by ring
  exact hb.trans (hcombine.trans (graphUniform_histogram_lower (by omega) (by omega) hx))

private theorem graphShatters_prefix {X Y : Type*} {F : Set (X → Y)} {d : ℕ} {x : Fin d → X}
    (hx : GraphShatters F x) {m : ℕ} (hm : m ≤ d) : GraphShatters F (x ∘ Fin.castLE hm) := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨y ∘ Fin.castLE hm,fun b => ?_⟩
  let c (i : Fin d) := if hi : i.val < m then b ⟨i.val,hi⟩ else false
  obtain ⟨f,hf,hfb⟩ := hy c
  exact ⟨f,hf,fun i => by simpa [c,Function.comp_apply,Fin.castLE_mk,i.isLt] using hfb (Fin.castLE hm i)⟩

theorem uniformDeviation_graph_lower_of_two {X Y : Type*} [Fintype X] [Fintype Y]
    {F : Set (X → Y)} {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) {x : Fin d → X}
    (hx : GraphShatters F x) : (1/32:ℝ)*min 1 (Real.sqrt ((d:ℝ)/n)) ≤ uniformDeviation F n := by
  by_cases h : d ≤ n
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (uniformDeviation_graph_lower_large_sample hd h hx)
  · by_cases hn2 : 2 ≤ n
    · have hl := uniformDeviation_graph_lower_large_sample hn2 le_rfl (graphShatters_prefix hx (m := n) (by omega))
      have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [div_self hh,Real.sqrt_one,mul_one] at hl
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring)).trans hl
    · have hn1 : n = 1 := by omega
      subst n
      have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      have hq : (1:ℝ)/d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hd'
      have hl := uniformDeviation_graph_unseen_lower (n := 1) (by decide) (by omega) hx
      calc
        _ ≤ (1/32:ℝ)*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ ≤ 1-(1:ℝ)/d := by linarith
        _ ≤ _ := by exact_mod_cast hl

theorem uniformDeviation_mono {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {F G : Set (X → Y)} (hF : F.Nonempty) (hFG : F ⊆ G) {n : ℕ} (hn : 0 < n) :
    uniformDeviation F n ≤ uniformDeviation G n := by
  unfold uniformDeviation
  letI : Nonempty (Law (X × Y)) := ⟨Law.point (Classical.choice ‹Nonempty X›,Classical.choice ‹Nonempty Y›)⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  have hG := hF.mono hFG
  have hbd (p' : Law (X × Y)) (s : LabeledSample X Y n) :
      BddAbove ((fun f => |empiricalLoss s f-populationLoss p' f|) '' G) := by
    refine ⟨1,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact deviation_le_one hn p' s f
  have hb : BddAbove (Set.range fun p' : Law (X × Y) =>
      (Law.pi (fun _ : Fin n => p')).expect fun s =>
        sSup ((fun f => |empiricalLoss s f-populationLoss p' f|) '' G)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨p',rfl⟩
    apply Law.expect_le_one
    intro s
    apply csSup_le (hG.image _)
    rintro _ ⟨g,_,rfl⟩
    exact deviation_le_one hn p' s g
  refine le_trans ?_ (le_csSup hb ⟨p,rfl⟩)
  apply Law.expect_mono
  intro s
  exact csSup_le_csSup (hbd p s) (hF.image _) (fun _ ⟨f,hf,he⟩ => ⟨f,hFG hf,he⟩)

theorem uniformDeviation_graph_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {F : Set (X → Y)} {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x : Fin d → X}
    (hx : GraphShatters F x) : (1/32:ℝ)*min 1 (Real.sqrt ((d:ℝ)/n)) ≤ uniformDeviation F n := by
  by_cases h : 2 ≤ d
  · exact uniformDeviation_graph_lower_of_two hn h hx
  have h1 : d = 1 := by omega
  subst d
  obtain ⟨y,hy⟩ := hx
  obtain ⟨f,hf,hbf⟩ := hy (fun _ => false)
  letI : Nonempty X := ⟨x 0⟩
  letI : Nonempty Y := ⟨y 0⟩
  have hne : f (x 0) ≠ y 0 := by
    intro he
    have := (hbf 0).mp he
    cases this
  have hmono := uniformDeviation_mono (F := {f}) (G := F) ⟨f,rfl⟩
    (fun g hg => (Set.mem_singleton_iff.mp hg).symm ▸ hf) hn
  have hS := (uniformDeviation_singleton_sqrt f ⟨_,_,hne⟩ hn).1.trans hmono
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : Real.sqrt (1/(n:ℝ)) = 1/Real.sqrt (n:ℝ) := by rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ?_
  rw [Nat.cast_one,he]
  apply le_trans _ hS
  have hq : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnp
  field_simp
  nlinarith

end
end LeanPapers.DirectSums.Risk
