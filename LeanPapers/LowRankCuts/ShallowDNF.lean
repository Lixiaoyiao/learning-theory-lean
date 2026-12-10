import LeanPapers.LowRankCuts.Sampling

/-! A finite block-query decision tree for truncating a width-b DNF. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

/-- Read all bits in a finite block, then follow its assignment's child.
The depth counts Boolean coordinate queries. -/
inductive BlockReadTree (I : Type*) where
  | leaf (value : Bool)
  | query (S : Finset I) (next : Cube ↥S → BlockReadTree I)

namespace BlockReadTree

def eval {I : Type*} : BlockReadTree I → Cube I → Bool
  | .leaf b, _ => b
  | .query _ next, z => (next (fun i => z i.val)).eval z

def within {I : Type*} (A : Finset I) : BlockReadTree I → Prop
  | .leaf _ => True
  | .query S children => S ⊆ A ∧ ∀ p, within A (children p)

theorem eval_agrees {I : Type*} {A : Finset I} (t : BlockReadTree I)
    (h : t.within A) {x y : Cube I} (he : ∀ i ∈ A, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | leaf b => rfl
  | query S next ih =>
    have hSame : (fun i : ↥S => x i.val) = fun i : ↥S => y i.val :=
      funext (fun i => he i.val (h.1 i.property))
    change (next (fun i => x i.val)).eval x = (next (fun i => y i.val)).eval y
    rw [hSame]
    exact ih _ (h.2 _)

def depth {I : Type*} : BlockReadTree I → ℕ
  | .leaf _ => 0
  | .query S next => S.card + (Finset.univ : Finset (Cube ↥S)).sup (fun p => depth (next p))

private theorem depth_query_le {I : Type*} (S : Finset I) (next : Cube ↥S → BlockReadTree I)
    {h : ℕ} (hn : ∀ p, (next p).depth ≤ h) : (query S next).depth ≤ S.card+h :=
  Nat.add_le_add_left (Finset.sup_le (fun p _ => hn p)) _

end BlockReadTree

variable {I T : Type*}

def dnfAccepted (terms : Finset T) (conj : T → Conjunction I) (z : Cube I) : Prop :=
  ∃ i ∈ terms, (conj i).holds z

def readAssignment (S : Finset I) (p : Cube ↥S) : Cube I :=
  fun i => if hi : i ∈ S then p ⟨i,hi⟩ else false

def survivingTerms (terms : Finset T) (conj : T → Conjunction I) (S : Finset I)
    (p : Cube ↥S) : Finset T :=
  terms.filter (fun i => (conj i).headCompatible S (readAssignment S p))

/-- Test one still compatible residual term per round. Condition the
remaining terms on the observed assignment of that term's support. -/
def shallowDNFTree : ℕ → Finset T → (T → Conjunction I) → BlockReadTree I
  | 0, _, _ => .leaf false
  | q+1, terms, conj =>
    if he : terms.Nonempty then
      let c := conj he.choose
      .query c.support (fun p =>
        if p = (fun v : ↥c.support => c.value v.val) then .leaf true
        else shallowDNFTree q (survivingTerms terms conj c.support p) (fun j => (conj j).remaining c.support))
    else .leaf false

theorem shallowDNFTree_within (q : ℕ) (terms : Finset T) (conj : T → Conjunction I) (A : Finset I)
    (h : ∀ i ∈ terms, (conj i).support ⊆ A) : (shallowDNFTree q terms conj).within A := by
  induction q generalizing terms conj with
  | zero => trivial
  | succ q ih =>
    by_cases he : terms.Nonempty
    · let c := conj he.choose
      simp only [shallowDNFTree,dif_pos he,BlockReadTree.within]
      refine ⟨h he.choose he.choose_spec,fun p => ?_⟩
      change (if p = (fun v : ↥c.support => c.value v.val) then .leaf true else
        shallowDNFTree q (survivingTerms terms conj c.support p) (fun j => (conj j).remaining c.support)).within A
      by_cases hp : p = (fun v : ↥c.support => c.value v.val)
      · rw [if_pos hp]
        trivial
      · rw [if_neg hp]
        apply ih
        intro i hi
        exact Finset.sdiff_subset.trans (h _ (Finset.mem_filter.mp hi).1)
    · simp only [shallowDNFTree,dif_neg he,BlockReadTree.within]

/-- The actual total number of queried coordinates is at most b per
retained round. Conditioning removes literals, so it does not raise b. -/
theorem shallowDNFTree_depth (q : ℕ) (terms : Finset T) (conj : T → Conjunction I) {b : ℕ}
    (h : ∀ i ∈ terms, (conj i).support.card ≤ b) : (shallowDNFTree q terms conj).depth ≤ q*b := by
  induction q generalizing terms conj with
  | zero => simp [shallowDNFTree,BlockReadTree.depth]
  | succ q ih =>
    by_cases he : terms.Nonempty
    · let c := conj he.choose
      simp only [shallowDNFTree,dif_pos he,Nat.succ_mul]
      refine (BlockReadTree.depth_query_le _ _ (h := q*b) (fun p => ?_)).trans
        (by simpa only [Nat.add_comm] using Nat.add_le_add_right (h he.choose he.choose_spec) (q*b))
      change (if p = (fun v : ↥c.support => c.value v.val) then .leaf true else
        shallowDNFTree q (survivingTerms terms conj c.support p) (fun j => (conj j).remaining c.support)).depth ≤ q*b
      by_cases hp : p = (fun v : ↥c.support => c.value v.val)
      · rw [if_pos hp]
        exact Nat.zero_le _
      · rw [if_neg hp]
        apply ih
        intro i hi
        exact (Finset.card_le_card Finset.sdiff_subset).trans (h _ (Finset.mem_filter.mp hi).1)
    · simp only [shallowDNFTree,dif_neg he,BlockReadTree.depth]
      exact Nat.zero_le _

/-- Each sampled assignment fixes precisely the variables in S. -/
theorem dnfAccepted_conditioned (terms : Finset T) (conj : T → Conjunction I)
    (S : Finset I) (p : Cube ↥S) (z : Cube I) :
    dnfAccepted terms conj (fiberInput S (readAssignment S p) z) ↔
      dnfAccepted (survivingTerms terms conj S p) (fun i => (conj i).remaining S) z := by
  simp only [dnfAccepted,survivingTerms,Finset.mem_filter,Conjunction.holds_fiberInput]
  constructor
  · rintro ⟨i,hi,hc,hr⟩
    exact ⟨i,⟨hi,hc⟩,hr⟩
  · rintro ⟨i,⟨hi,hc⟩,hr⟩
    exact ⟨i,hi,hc,hr⟩

private theorem dnfSelectedTerm_holds {c : Conjunction I} (p : Cube ↥c.support) (z : Cube I)
    (hp : p = fun v : ↥c.support => c.value v.val) :
    c.holds (fiberInput c.support (readAssignment c.support p) z) := by
  intro i hi
  simpa only [fiberInput,readAssignment,if_pos hi,dif_pos hi] using congrFun hp ⟨i,hi⟩

/-- The residual branch sees exactly the new free input. All its future
queries lie outside the block just read. -/
theorem shallowDNFTree_eval_conditioned [Fintype I] (q : ℕ) (terms : Finset T) (conj : T → Conjunction I)
    (he : terms.Nonempty) (p : Cube ↥((conj he.choose).support)) (z : Cube I) :
    let c := conj he.choose
    (shallowDNFTree (q+1) terms conj).eval (fiberInput c.support (readAssignment c.support p) z) =
      if p = (fun v : ↥c.support => c.value v.val) then true
      else (shallowDNFTree q (survivingTerms terms conj c.support p) (fun i => (conj i).remaining c.support)).eval z := by
  classical
  let c := conj he.choose
  let S := c.support
  let sample := fiberInput S (readAssignment S p) z
  have hRead : (fun i : ↥S => sample i.val) = p := by
    funext i
    simp only [sample,fiberInput,readAssignment,if_pos i.property,dif_pos i.property]
  change (shallowDNFTree (q+1) terms conj).eval sample = _
  simp only [shallowDNFTree,dif_pos he,BlockReadTree.eval]
  change (if (fun i : ↥S => sample i.val) = _ then _ else _ : BlockReadTree I).eval sample = _
  rw [hRead]
  let target : Cube ↥S := fun v => c.value v.val
  let residual := shallowDNFTree q (survivingTerms terms conj S p) (fun i => (conj i).remaining S)
  change (if p = target then BlockReadTree.leaf true else residual).eval sample =
    if p = target then true else residual.eval z
  by_cases h : p = target
  · simp only [if_pos h,BlockReadTree.eval]
  · simp only [if_neg h]
    apply BlockReadTree.eval_agrees (A := Sᶜ)
    · apply shallowDNFTree_within
      intro i _ j hj
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
    · intro i hi
      exact if_neg (Finset.mem_compl.mp hi)

private def blockSampleEquiv [Fintype I] (S : Finset I) :
    Cube I ≃ Cube ↥S × Cube {i : I // i ∉ S} :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)

private theorem blockSampleEquiv_inv [Fintype I] (S : Finset I) (p : Cube ↥S)
    (a : Cube {i : I // i ∉ S}) (z : Cube I) (h : ∀ i : {i : I // i ∉ S}, z i.val = a i) :
    (blockSampleEquiv S).symm (p,a) = fiberInput S (readAssignment S p) z := by
  funext i
  by_cases hi : i ∈ S
  · simp [blockSampleEquiv,Equiv.piEquivPiSubtypeProd,fiberInput,readAssignment,hi]
  · simp [blockSampleEquiv,Equiv.piEquivPiSubtypeProd,fiberInput,hi,h ⟨i,hi⟩]

/-- Uniform averaging can sample a queried block independently, with an
independent full word providing the remaining free bits. -/
theorem average_over_block_and_free [Fintype I] (S : Finset I) (f : Cube I → ℝ) :
    average f = average (fun p : Cube ↥S => average (fun z : Cube I =>
      f (fiberInput S (readAssignment S p) z))) := by
  classical
  let e := blockSampleEquiv S
  rw [← average_equiv e.symm,average_prod]
  apply congrArg (average (Ω := Cube ↥S))
  funext p
  rw [← average_equiv e.symm (fun z : Cube I => f (fiberInput S (readAssignment S p) z)),average_prod]
  have h (a : Cube ↥S) (b : Cube {i : I // i ∉ S}) :
      fiberInput S (readAssignment S p) (e.symm (a,b)) = e.symm (p,b) := by
    apply (blockSampleEquiv_inv S p b (e.symm (a,b)) ?_).symm
    intro i
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (a,b))) i
  simp only [h,average_const]

private theorem q_geometric_nonneg (b : ℕ) : 0 ≤ 1-(2:ℝ)⁻¹^b := by
  have h : (2:ℝ)⁻¹^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The misses decay by a factor at most 1−2^{-b} per round. The
algorithm may also reject early when no compatible terms remain. -/
theorem shallowDNFTree_disagreement_bound [Fintype I] (q : ℕ) (terms : Finset T)
    (conj : T → Conjunction I) {b : ℕ} (hw : ∀ i ∈ terms, (conj i).support.card ≤ b) :
    eventMass (fun z => (shallowDNFTree q terms conj).eval z = true ↔ ¬dnfAccepted terms conj z) ≤
      (1-(2:ℝ)⁻¹^b)^q := by
  classical
  induction q generalizing terms conj with
  | zero =>
    rw [pow_zero,← average_const (Ω := Cube I) (1:ℝ)]
    exact average_mono (fun z => by unfold indicator; split <;> norm_num)
  | succ q ih =>
    by_cases he : terms.Nonempty
    · let c := conj he.choose
      let S := c.support
      let target : Cube ↥S := fun i => c.value i.val
      let α : ℝ := (1-(2:ℝ)⁻¹^b)^q
      let err (x : Cube I) := indicator
        (fun z => (shallowDNFTree (q+1) terms conj).eval z = true ↔ ¬dnfAccepted terms conj z) x
      change average err ≤ _
      rw [average_over_block_and_free S err]
      have hCond (p : Cube ↥S) : average (fun z => err (fiberInput S (readAssignment S p) z)) ≤
          if p = target then 0 else α := by
        by_cases hp : p = target
        · rw [if_pos hp,← average_const (Ω := Cube I) (0:ℝ)]
          apply average_mono
          intro z
          have hEval := shallowDNFTree_eval_conditioned q terms conj he p z
          change _ = (if p = target then true else _) at hEval
          rw [if_pos hp] at hEval
          change (shallowDNFTree (q+1) terms conj).eval (fiberInput S (readAssignment S p) z) = true at hEval
          have hAcc : dnfAccepted terms conj (fiberInput S (readAssignment S p) z) :=
            ⟨he.choose,he.choose_spec,dnfSelectedTerm_holds p z hp⟩
          simp [err,hEval,hAcc,indicator]
        · rw [if_neg hp]
          have hStep (z : Cube I) : err (fiberInput S (readAssignment S p) z) =
              indicator (fun x => (shallowDNFTree q (survivingTerms terms conj S p)
                (fun t => (conj t).remaining S)).eval x = true ↔
                ¬dnfAccepted (survivingTerms terms conj S p) (fun t => (conj t).remaining S) x) z := by
            have heval := shallowDNFTree_eval_conditioned q terms conj he p z
            change _ = (if p = target then true else _) at heval
            rw [if_neg hp] at heval
            change (shallowDNFTree (q+1) terms conj).eval (fiberInput S (readAssignment S p) z) =
              (shallowDNFTree q (survivingTerms terms conj S p) (fun i => (conj i).remaining S)).eval z at heval
            let Q := (shallowDNFTree q (survivingTerms terms conj S p)
              (fun i => (conj i).remaining S)).eval z = true ↔
                ¬ dnfAccepted (survivingTerms terms conj S p) (fun i => (conj i).remaining S) z
            have hEquiv : ((shallowDNFTree (q+1) terms conj).eval
                (fiberInput S (readAssignment S p) z) = true ↔
              ¬ dnfAccepted terms conj (fiberInput S (readAssignment S p) z)) ↔ Q := by
              unfold Q
              rw [heval,dnfAccepted_conditioned]
            unfold err indicator
            by_cases hQ : Q
            · exact (if_pos (hEquiv.mpr hQ)).trans (if_pos hQ).symm
            · exact (if_neg (fun h => hQ (hEquiv.mp h))).trans (if_neg hQ).symm
          simp_rw [hStep]
          exact ih _ _ (fun i hi =>
            (Finset.card_le_card Finset.sdiff_subset).trans (hw _ (Finset.mem_filter.mp hi).1))
      refine (average_mono hCond).trans ?_
      have hMass : average (indicator (fun p : Cube ↥S => p = target)) = (2:ℝ)⁻¹^S.card := by
        have hSum : (∑ p : Cube ↥S, indicator (fun x => x = target) p) = 1 := by
          rw [Finset.sum_eq_single target]
          · exact if_pos rfl
          · intro p _ hp
            exact if_neg hp
          · intro h
            exact (h (Finset.mem_univ _)).elim
        simp [average,hSum,Fintype.card_bool,inv_pow]
      have hA (p : Cube ↥S) : (if p = target then (0:ℝ) else α) =
          α * (1-indicator (fun x : Cube ↥S => x = target) p) := by
        by_cases h : p = target <;> simp [indicator,h]
      simp_rw [hA]
      rw [average_const_mul,average_sub,average_const,hMass,pow_succ]
      have hS : S.card ≤ b := hw _ he.choose_spec
      have hSmall : (2:ℝ)⁻¹^b ≤ (2:ℝ)⁻¹^S.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hSmall _) (pow_nonneg (q_geometric_nonneg b) _)
    · have hEmpty : terms = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst terms
      simp only [shallowDNFTree,Finset.not_nonempty_empty,dif_neg,BlockReadTree.eval,dnfAccepted,
        Finset.notMem_empty,false_and,exists_false,not_false_eq_true,Bool.false_eq_true,false_iff,not_true_eq_false]
      have hZero : indicator (fun _ : Cube I => False) = fun _ => 0 :=
        funext (fun _ => if_neg id)
      rw [eventMass,hZero,average_const]
      exact pow_nonneg (q_geometric_nonneg b) _

end

end LeanPapers.LowRankCuts

