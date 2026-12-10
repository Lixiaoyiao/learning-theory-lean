import LeanPapers.DirectSums.Risk.MeasurableFiniteChoice
import LeanPapers.DirectSums.Risk.OneInclusion
import LeanPapers.DirectSums.Risk.PointwiseGraphDeviation

/-! Measurable ordered-pool one-inclusion for countable pointwise loss cores. -/

open MeasureTheory Set Filter
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

omit [MeasurableEq Y] in
private theorem measurable_deleteCoord {n : ℕ} (i : Fin (n+1)) :
    Measurable (DS.deleteCoord (Y := Y) i) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_apply (i.succAbove j))

private theorem measurableSet_eq_finitePi {Q : Type*} [MeasurableSpace Q] {n : ℕ}
    {f g : Q → Fin n → Y} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {q | f q = g q} := by
  have he : {q | f q = g q} = ⋂ j : Fin n, {q | f q j = g q j} := by
    ext q
    simp [funext_iff]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_eq_fun
    ((measurable_pi_apply j).comp hf) ((measurable_pi_apply j).comp hg))

/-- For a countable pointwise loss core, one measurable orientation uses
only the ordered input pool, held-out index and visible training labels.
On every realizable label row, at most `d` held-out directions are wrong. -/
theorem exists_measurable_ordered_oneInclusion {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d n : ℕ} (hD : DS.AtMost H 1 d) [Nonempty Y] :
    ∃ predict : (Fin (n+1) → X) → Fin (n+1) → (Fin n → Y) → Y,
      Measurable (fun q : Fin (n+1) × ((Fin (n+1) → X) × (Fin n → Y)) => predict q.2.1 q.1 q.2.2) ∧
      ∀ (x : Fin (n+1) → X) f, f ∈ H →
        ((Finset.univ : Finset (Fin (n+1))).filter
          (fun i => predict x i (DS.deleteCoord i (f ∘ x)) ≠ f (x i))).card ≤ d := by
  obtain ⟨G,hGH,hGc,hApprox⟩ := hCore
  have hG : G.Nonempty := by
    obtain ⟨f,hf⟩ := hH
    obtain ⟨seq,_⟩ := hApprox f hf
    exact ⟨(seq 0).val,(seq 0).property⟩
  letI : Nonempty ↥G := hG.coe_sort
  letI : Countable ↥G := Set.countable_coe_iff.mpr hGc
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat ↥G
  let Pool := Fin (n+1) → X
  let Visible := Fin n → Y
  let Direction := Fin (n+1)
  let A := Finset Direction
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let row (x : Pool) (j : ℕ) := (enum j).val ∘ x
  have hRow (j : ℕ) : Measurable (fun x => row x j) :=
    measurable_pi_iff.mpr (fun i => (hMeas _ (hGH (enum j).property)).comp (measurable_pi_apply i))
  let C (x : Pool) (j k : ℕ) (s t : A) := n+1-d ≤ s.card ∧
    ∀ i : Direction, i ∈ s → i ∈ t →
      DS.deleteCoord i (row x j) = DS.deleteCoord i (row x k) → row x j i = row x k i
  have hC (j k : ℕ) (s t : A) : MeasurableSet {x | C x j k s t} := by
    have hEach (i : Direction) : MeasurableSet {x : Pool | i ∈ s → i ∈ t →
        DS.deleteCoord i (row x j) = DS.deleteCoord i (row x k) → row x j i = row x k i} := by
      by_cases hs : i ∈ s
      · by_cases ht : i ∈ t
        · have he : {x : Pool | i ∈ s → i ∈ t →
              DS.deleteCoord i (row x j) = DS.deleteCoord i (row x k) → row x j i = row x k i} =
              {x : Pool | DS.deleteCoord i (row x j) = DS.deleteCoord i (row x k)}ᶜ ∪
                {x : Pool | row x j i = row x k i} := by
            ext x
            simp [hs,ht,imp_iff_not_or]
          rw [he]
          exact (measurableSet_eq_finitePi ((measurable_deleteCoord i).comp (hRow j))
            ((measurable_deleteCoord i).comp (hRow k))).compl.union
              (measurableSet_eq_fun ((measurable_pi_apply i).comp (hRow j))
                ((measurable_pi_apply i).comp (hRow k)))
        · simp [ht]
      · simp [hs]
    have he : {x | C x j k s t} = {x : Pool | n+1-d ≤ s.card} ∩ ⋂ i : Direction,
        {x : Pool | i ∈ s → i ∈ t → DS.deleteCoord i (row x j) = DS.deleteCoord i (row x k) →
          row x j i = row x k i} := by
      ext x
      simp [C]
    rw [he]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter hEach)
  have hFinite (x : Pool) (K : ℕ) : ∃ a : Fin K → A, ∀ j k : Fin K, C x j k (a j) (a k) := by
    let V := (Finset.univ : Finset (Fin K)).image (fun j : Fin K => row x j)
    have hV : DS.AtMost (↑V : Set (Fin (n+1) → Y)) 1 d := by
      apply DS.atMost_of_indexed_trace 1 d (by decide) hD x
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(enum j).val,hGH (enum j).property,rfl⟩
    obtain ⟨pred,hPred⟩ := exists_oneInclusion V hV
    let a (j : Fin K) : A := (Finset.univ : Finset Direction).filter (fun i =>
      pred i (DS.deleteCoord i (row x j)) = row x j i)
    refine ⟨a,fun j k => ⟨?_,?_⟩⟩
    · have hr : row x j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      let bad := (Finset.univ : Finset Direction).filter (fun i =>
        ¬ pred i (DS.deleteCoord i (row x j)) = row x j i)
      have hBad : bad.card ≤ d := hPred (row x j) hr
      have hPart : (a j).card + bad.card = n+1 := by
        simpa only [a,bad,Finset.card_univ,Fintype.card_fin,Direction] using
          (Finset.univ : Finset Direction).card_filter_add_card_filter_not
            (fun i => pred i (DS.deleteCoord i (row x j)) = row x j i)
      change n+1-d ≤ (a j).card
      omega
    · intro i hi hj he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      exact hi'.symm.trans ((congrArg (pred i) he).trans hj')
  obtain ⟨win,hWinM,hWin⟩ := exists_measurable_finiteChoice_of_finiteRestrictions C hC hFinite
  let Query := Direction × (Pool × Visible)
  let hit (q : Query) (j : ℕ) := q.1 ∈ win q.2.1 j ∧ DS.deleteCoord q.1 (row q.2.1 j) = q.2.2
  have hHitM (j : ℕ) : MeasurableSet {q | hit q j} := by
    have hh : Measurable (fun q => decide (hit q j)) := by
      apply measurable_from_prod_countable_right
      intro i
      apply Measurable.ite _ measurable_const measurable_const
      exact ((Set.to_countable {s : A | i ∈ s}).measurableSet.preimage
        (((measurable_pi_apply j).comp hWinM).comp measurable_fst)).inter
        (measurableSet_eq_finitePi ((measurable_deleteCoord i).comp ((hRow j).comp measurable_fst)) measurable_snd)
    simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using
      (MeasurableSet.singleton true).preimage hh
  have hSome : MeasurableSet {q | ∃ j, hit q j} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hHitM
  let accept (q : Query) (j : ℕ) := hit q j ∨ ((¬ ∃ k, hit q k) ∧ j = 0)
  have hAccept (q : Query) : ∃ j, accept q j := by
    by_cases h : ∃ k, hit q k
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,Or.inl hj⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  let pick (q : Query) := Nat.find (hAccept q)
  have hPick : Measurable pick := by
    apply measurable_find
    intro j
    exact (hHitM j).union (hSome.compl.inter (MeasurableSet.const _))
  let P (q : Query) := row q.2.1 (pick q) q.1
  have hPM : Measurable P := by
    have hEval : Measurable (fun jq : ℕ × Query => row jq.2.2.1 jq.1 jq.2.1) := by
      apply measurable_from_prod_countable_right
      intro j
      apply measurable_from_prod_countable_right
      intro i
      exact (measurable_pi_apply i).comp ((hRow j).comp measurable_fst)
    exact hEval.comp (hPick.prodMk measurable_id)
  refine ⟨fun x i ys => P (i,x,ys),hPM,fun x f hf => ?_⟩
  obtain ⟨seq,hs⟩ := hApprox f hf
  have he : ∀ᶠ k in atTop, ∀ i : Direction, booleanLoss (seq k).val (x i,f (x i)) =
      booleanLoss f (x i,f (x i)) := eventually_all.mpr (fun i => hs (x i,f (x i)))
  obtain ⟨k,hk⟩ := he.exists
  obtain ⟨j,hj⟩ := hEnum (seq k)
  have hFit : row x j = f ∘ x := by
    funext i
    change (enum j).val (x i) = f (x i)
    rw [hj]
    simpa [booleanLoss] using hk i
  have hCorrect (i : Direction) (hi : i ∈ win x j) : P (i,x,DS.deleteCoord i (f ∘ x)) = f (x i) := by
    let q : Query := (i,x,DS.deleteCoord i (f ∘ x))
    have hHit : hit q j := ⟨hi,by change DS.deleteCoord i (row x j) = _; rw [hFit]⟩
    have hJ : hit q (pick q) := (Nat.find_spec (hAccept q)).resolve_right (fun hn => hn.1 ⟨j,hHit⟩)
    have hEq : row x (pick q) i = row x j i := (hWin x (pick q) j).2 i hJ.1 hi (hJ.2.trans hHit.2.symm)
    exact hEq.trans (congrFun hFit i)
  have hSize : n+1-d ≤ (win x j).card := (hWin x j j).1
  let good := (Finset.univ : Finset Direction).filter (fun i =>
    P (i,x,DS.deleteCoord i (f ∘ x)) = f (x i))
  let bad := (Finset.univ : Finset Direction).filter (fun i =>
    ¬ P (i,x,DS.deleteCoord i (f ∘ x)) = f (x i))
  have hCount : (win x j).card ≤ good.card :=
    Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCorrect i hi⟩)
  have hPart : good.card + bad.card = n+1 := by
    simpa only [good,bad,Finset.card_univ,Fintype.card_fin,Direction] using
      (Finset.univ : Finset Direction).card_filter_add_card_filter_not
        (fun i => P (i,x,DS.deleteCoord i (f ∘ x)) = f (x i))
  change bad.card ≤ d
  omega

end LeanPapers.DirectSums.Risk
