import LeanPapers.LowRankCuts.SmallDNFClass
import LeanPapers.LowRankCuts.PlantedStability

/-! Restriction and gating preserve the term budget of the planted experiment. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

private def leftSliceConjunction {X Y I : Type*} [Fintype X] (e : X ⊕ Y ≃ I) (T : Conjunction I) :
    Conjunction X := ⟨Finset.univ.filter (fun i => e (.inl i) ∈ T.support),fun i => T.value (e (.inl i))⟩

private def compatibleWithRight {X Y I : Type*} (e : X ⊕ Y ≃ I) (T : Conjunction I) (y : Cube Y) : Prop :=
  ∀ j : Y, e (.inr j) ∈ T.support → y j = T.value (e (.inr j))

private theorem leftSliceConjunction_iff {X Y I : Type*} [Fintype X] (e : X ⊕ Y ≃ I)
    (T : Conjunction I) (x : Cube X) (y : Cube Y) :
    T.holds (joinCube e x y) ↔ compatibleWithRight e T y ∧ (leftSliceConjunction e T).holds x := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun i hi => ?_⟩
    · simpa [joinCube] using h (e (.inr j)) hj
    · simpa [joinCube,leftSliceConjunction] using h (e (.inl i)) (Finset.mem_filter.mp hi).2
  · rintro ⟨hY,hX⟩ i hi
    have he := e.apply_symm_apply i
    cases hEq : e.symm i with
    | inl j =>
      rw [hEq] at he
      subst i
      simpa [joinCube,leftSliceConjunction] using hX j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    | inr j =>
      rw [hEq] at he
      subst i
      simpa [joinCube] using hY j hi

theorem smallDNF_leftSlice {X Y I : Type*} [Fintype X] (e : X ⊕ Y ≃ I)
    {s : ℕ} {c : Cube I → ℝ} (hc : c ∈ smallDNFClass I s) (y : Cube Y) :
    (fun x => c (joinCube e x y)) ∈ smallDNFClass X s := by
  rcases hc with ⟨m,hm,T,rfl⟩
  let U := Finset.univ.filter (fun i : Fin m => compatibleWithRight e (T i) y)
  let index : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  have hCard : Fintype.card U ≤ s := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans (by simpa using hm)
  refine ⟨Fintype.card U,hCard,fun i => leftSliceConjunction e (T (index i).val),funext (fun x => ?_)⟩
  have he : (∃ i : Fin m, (T i).holds (joinCube e x y)) ↔
      ∃ j : Fin (Fintype.card U), (leftSliceConjunction e (T (index j).val)).holds x := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨hy,hx⟩ := (leftSliceConjunction_iff e (T i) x y).mp hi
      let j : U := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
      exact ⟨index.symm j,by simpa only [index.apply_symm_apply] using hx⟩
    · rintro ⟨j,hx⟩
      exact ⟨(index j).val,(leftSliceConjunction_iff e _ x y).mpr
        ⟨(Finset.mem_filter.mp (index j).property).2,hx⟩⟩
  simp only [dnfSign,Finset.mem_univ,true_and,he]

theorem smallDNF_planted_false_slice {I J : Type*} [Fintype I]
    {s : ℕ} {c : Cube (PlantVariables I J) → ℝ} (hc : c ∈ smallDNFClass (PlantVariables I J) s) (z : Cube J) :
    (fun x => c (plantInput x z false)) ∈ smallDNFClass I s :=
  smallDNF_leftSlice (Equiv.refl _) hc (Sum.elim z (fun _ => false))

theorem smallDNF_planted_true_slice {I J : Type*} [Fintype J]
    {s : ℕ} {c : Cube (PlantVariables I J) → ℝ} (hc : c ∈ smallDNFClass (PlantVariables I J) s) (x : Cube I) :
    (fun z => c (plantInput x z true)) ∈ smallDNFClass J s := by
  let e : J ⊕ (I ⊕ Unit) ≃ PlantVariables I J := (Equiv.sumAssoc J I Unit).symm.trans
    (((Equiv.sumComm J I).sumCongr (Equiv.refl Unit)).trans (Equiv.sumAssoc I J Unit))
  have h (z : Cube J) : joinCube e z (Sum.elim x (fun _ => true)) = plantInput x z true := by
    funext i
    rcases i with i | (j | ⟨⟩) <;> rfl
  simpa only [h] using smallDNF_leftSlice e hc (Sum.elim x (fun _ => true))

private def falseGatedConjunction {I J : Type*} (T : Conjunction I) : Conjunction (PlantVariables I J) :=
  ⟨insert (.inr (.inr ())) (T.support.map ⟨Sum.inl,Sum.inl_injective⟩),
    Sum.elim T.value (fun _ => false)⟩

private theorem falseGatedConjunction_iff {I J : Type*} (T : Conjunction I)
    (x : Cube I) (z : Cube J) (b : Bool) :
    (falseGatedConjunction T).holds (plantInput x z b) ↔ T.holds x ∧ b = false := by
  constructor
  · intro h
    refine ⟨fun i hi => h (.inl i) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi)),?_⟩
    exact h (.inr (.inr ())) (Finset.mem_insert_self _ _)
  · rintro ⟨hx,hb⟩ i hi
    obtain rfl | hmap := Finset.mem_insert.mp hi
    · exact hb
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hmap
      exact hx j hj

def plantGateComparator {I J : Type*} (c : Cube I → ℝ) (u : Cube (PlantVariables I J)) : ℝ :=
  if u (.inr (.inr ())) then -1 else c (fun i => u (.inl i))

theorem smallDNF_plantGateComparator {I J : Type*} {s : ℕ} {c : Cube I → ℝ}
    (hc : c ∈ smallDNFClass I s) : plantGateComparator (J := J) c ∈ smallDNFClass (PlantVariables I J) s := by
  rcases hc with ⟨m,hm,T,rfl⟩
  refine ⟨m,hm,falseGatedConjunction ∘ T,funext (fun u => ?_)⟩
  obtain ⟨⟨⟨x,z⟩,b⟩,rfl⟩ := (plantInputEquiv I J).surjective u
  change (if b then -1 else dnfSign Finset.univ (fun i => (T i).holds) x) =
    dnfSign Finset.univ (fun i => (falseGatedConjunction (T i)).holds) (plantInput x z b)
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,dnfSign,Finset.mem_univ,true_and,
    falseGatedConjunction_iff,Bool.true_eq_false,and_false,and_true]
  all_goals simp

private theorem average_planted_bool (r : Bool → ℝ) : average r = (r false+r true)/2 := by
  rw [average,Fintype.card_bool,Fintype.sum_bool]
  norm_num
  ring

theorem plantedFunction_disagreement_split {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (f : Cube I → ℝ) (g : Cube J → ℝ) (c : Cube (PlantVariables I J) → ℝ) :
    disagreement (plantedFunction f g) c =
      (average (fun z => disagreement f (fun x => c (plantInput x z false)))+
        average (fun x => disagreement g (fun z => c (plantInput x z true))))/2 := by
  let lossF (x : Cube I) (z : Cube J) := if f x = c (plantInput x z false) then (0:ℝ) else 1
  let lossG (x : Cube I) (z : Cube J) := if g z = c (plantInput x z true) then (0:ℝ) else 1
  change _ = (average (fun z => average (fun x => lossF x z)) + average (fun x => average (lossG x)))/2
  unfold disagreement
  rw [← average_equiv (plantInputEquiv I J),average_prod]
  have h (x : Cube I × Cube J) :
      (average fun b : Bool => if plantedFunction f g (plantInputEquiv I J (x,b)) =
        c (plantInputEquiv I J (x,b)) then (0:ℝ) else 1) = (lossF x.1 x.2+lossG x.1 x.2)/2 := by
    rw [average_planted_bool]
    rfl
  simp_rw [h,div_eq_mul_inv,average_mul_const,average_add]
  congr 2
  · rw [← average_equiv (Equiv.prodComm (Cube J) (Cube I))]
    exact average_prod (fun p : Cube J × Cube I => lossF p.2 p.1)
  · exact average_prod (fun p : Cube I × Cube J => lossG p.1 p.2)

def smallDNFOpt {I : Type*} [Fintype I] [DecidableEq I] (s : ℕ) (f : Cube I → ℝ) : ℝ :=
  sInf (disagreement f '' smallDNFClass I s)

private theorem disagreement_nonneg {Ω : Type*} [Fintype Ω] (f h : Ω → ℝ) : 0 ≤ disagreement f h :=
  average_nonneg (fun _ => by split_ifs <;> norm_num)

theorem smallDNFOpt_le {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} (f : Cube I → ℝ) {c : Cube I → ℝ}
    (hc : c ∈ smallDNFClass I s) : smallDNFOpt s f ≤ disagreement f c :=
  csInf_le ⟨0,by rintro _ ⟨h,_,rfl⟩; exact disagreement_nonneg f h⟩ ⟨c,hc,rfl⟩

/-- Conditional on the table's uniform correlation bound, the augmented
optimum is forced into the predicted interval. The reference comparator
is gated to the negative label on the ancillary branch. -/
theorem plantedFunction_smallDNFOpt_bounds {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (s : ℕ) (f : Cube I → ℝ) {g : Cube J → ℝ} (hg : IsSigned g) {ν : ℝ}
    (hCorr : ∀ c ∈ smallDNFClass J s, |correlation g c| ≤ ν) :
    smallDNFOpt s f/2+1/4-ν/4 ≤ smallDNFOpt s (plantedFunction f g) ∧
      smallDNFOpt s (plantedFunction f g) ≤ smallDNFOpt s f/2+1/4+ν/4 := by
  let e := smallDNFOpt s f
  let E := smallDNFOpt s (plantedFunction f g)
  have hG (c : Cube J → ℝ) (hc : c ∈ smallDNFClass J s) :
      1/2-ν/2 ≤ disagreement g c ∧ disagreement g c ≤ 1/2+ν/2 := by
    rw [← signedError_eq_disagreement hg (smallDNFClass_isSigned hc),signedError]
    have h := abs_le.mp (hCorr c hc)
    constructor <;> linarith [h.1,h.2]
  constructor
  · apply le_csInf ((smallDNFClass_nonempty (PlantVariables I J) s).image _)
    rintro _ ⟨c,hc,rfl⟩
    rw [plantedFunction_disagreement_split f g c]
    have h0 : e ≤ average (fun z => disagreement f (fun x => c (plantInput x z false))) := by
      rw [← average_const (Ω := Cube J) e]
      exact average_mono (fun z => smallDNFOpt_le f (smallDNF_planted_false_slice hc z))
    have h1 : 1/2-ν/2 ≤ average (fun x => disagreement g (fun z => c (plantInput x z true))) := by
      rw [← average_const (Ω := Cube I) (1/2-ν/2)]
      exact average_mono (fun x => (hG _ (smallDNF_planted_true_slice hc x)).1)
    linarith
  · have hNeg : (fun _ : Cube J => (-1:ℝ)) ∈ smallDNFClass J s := by
      refine ⟨0,Nat.zero_le _,Fin.elim0,?_⟩
      funext z
      simp [dnfSign]
    have hUpper (c : Cube I → ℝ) (hc : c ∈ smallDNFClass I s) : E ≤ disagreement f c/2+1/4+ν/4 := by
      refine (smallDNFOpt_le _ (smallDNF_plantGateComparator hc)).trans ?_
      rw [plantedFunction_disagreement_split f g (plantGateComparator c)]
      change (average (fun _ : Cube J => disagreement f c) +
        average (fun _ : Cube I => disagreement g (fun _ => -1)))/2 ≤ _
      simp only [average_const]
      linarith [(hG _ hNeg).2]
    have hT : 2*(E-1/4-ν/4) ≤ e := by
      apply le_csInf ((smallDNFClass_nonempty I s).image _)
      rintro _ ⟨c,hc,rfl⟩
      linarith [hUpper c hc]
    linarith

end

end LeanPapers.LowRankCuts
