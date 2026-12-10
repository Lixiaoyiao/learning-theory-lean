import LeanPapers.DirectSums.FiniteVCDeviation
import LeanPapers.DirectSums.VCStrongVote

/-! Deterministic compression of total binary finite-VC classes via proper
weak learners and a fixed-size majority vote. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators
open Risk

noncomputable section

set_option maxHeartbeats 1100000

private def fitRecords {X : Type} {F : Set (X → Bool)} (hF : F.Nonempty)
    {k : ℕ} (records : Fin k → X × Bool) : X → Bool := by
  classical
  exact if h : ∃ f ∈ F, ∀ i, f (records i).1 = (records i).2 then h.choose else hF.some

private theorem fitRecords_mem {X : Type} {F : Set (X → Bool)} (hF : F.Nonempty)
    {k : ℕ} (records : Fin k → X × Bool) : fitRecords hF records ∈ F := by
  unfold fitRecords
  split
  · rename_i h
    exact h.choose_spec.1
  · exact hF.some_mem

private theorem fitRecords_correct {X : Type} {F : Set (X → Bool)} (hF : F.Nonempty)
    {k : ℕ} (records : Fin k → X × Bool)
    (h : ∃ f ∈ F, ∀ i, f (records i).1 = (records i).2) :
    ∀ i, fitRecords hF records (records i).1 = (records i).2 := by
  unfold fitRecords
  rw [dif_pos]
  exact h.choose_spec.2

private theorem bitValue_success_add_error (a b : Bool) :
    bitValue (decide (a = b)) + error a b = 1 := by
  cases a <;> cases b <;> norm_num [bitValue,error]

private theorem bitValue_failure_eq_error (a b : Bool) :
    bitValue (!(decide (a = b))) = error a b := by
  cases a <;> cases b <;> norm_num [bitValue,error]

private theorem complement_pullback_bound {X I : Type} {F : Set (X → Bool)}
    {d : ℕ} (hd : ∀ (n : ℕ) (x : Fin n → X), GraphShatters F x → n ≤ d)
    (x : I → X) (n : ℕ) (y : Fin n → I)
    (h : GraphShatters ((fun f i => !(f (x i))) '' F) y) : n ≤ d := by
  apply hd n (x ∘ y)
  obtain ⟨target,hT⟩ := h
  refine ⟨fun i => !(target i),fun word => ?_⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hFit⟩ := hT word
  refine ⟨f,hf,fun i => ?_⟩
  cases hf : f (x (y i)) <;> cases ht : target i <;>
    simpa [Function.comp_apply,hf,ht] using hFit i

private theorem exists_consistent_votes {X : Type} {F : Set (X → Bool)} (hF : F.Nonempty) :
    ∀ d, (∀ (n : ℕ) (x : Fin n → X × Bool), GraphShatters (successClass F) x → n ≤ d) →
      ∃ k n : ℕ, ∀ S : Finset (X × Bool), S.Nonempty → Represents (totalPartial F) S →
        ∃ votes : Fin n → Fin k → ↥S, ∀ r : ↥S,
          (n : ℝ)/2 < ∑ j, bitValue
            (decide (fitRecords hF (fun i => (votes j i).val) r.val.1 = r.val.2)) := by
  classical
  intro d hd
  obtain ⟨k,hk,weakApprox⟩ := exists_finiteVC_oneSided_approximation d
  obtain ⟨n,hn,strongApprox⟩ := exists_finiteVC_oneSided_approximation (2^(d+1))
  refine ⟨k,n,fun S hS hRealized => ?_⟩
  let I := ↥S
  letI : Nonempty I := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let E := Fin k → I
  let records (a : E) : Fin k → X × Bool := fun i => (a i).val
  let h (a : E) := fitRecords hF (records a)
  let truth (i : I) := i.val.2
  let predict (a : E) (i : I) := h a i.val.1
  let success (a : E) (r : X × Bool) := decide (h a r.1 = r.2)
  have hSuccess (a : E) : success a ∈ successClass F :=
    ⟨h a,fitRecords_mem hF (records a),funext (fun r => by
      by_cases hr : h a r.1 = r.2 <;> simp [success,hr])⟩
  obtain ⟨_,⟨target,htarget,rfl⟩,hFit⟩ := hRealized
  have hWeak (p : Law I) : ∃ a : E, p.expect (fun i => error (predict a i) (truth i)) ≤ 1/8 := by
    let G : Set (I → Bool) := (fun f i => !(f i.val)) '' successClass F
    have hG (m : ℕ) (x : Fin m → I) (hx : GraphShatters G x) : m ≤ d :=
      complement_pullback_bound hd Subtype.val m x hx
    obtain ⟨a,ha⟩ := weakApprox I p G hG
    refine ⟨a,?_⟩
    have hGood := fitRecords_correct hF (records a)
      ⟨target,htarget,fun i => Option.some.inj (hFit (a i).val (a i).property)⟩
    have hFail : (fun i : I => !(success a i.val)) ∈ G := ⟨success a,hSuccess a,rfl⟩
    have he := ha _ hFail
    have hZero (i : Fin k) : bitValue (!(success a (a i).val)) = 0 := by
      change bitValue (!(decide (h a (a i).val.1 = (a i).val.2))) = 0
      rw [bitValue_failure_eq_error]
      simp [error,h,records,hGood i]
    simp only [hZero,Finset.sum_const_zero,sub_zero] at he
    have hExp : p.expect (fun i => bitValue (!(success a i.val))) =
        p.expect (fun i => error (predict a i) (truth i)) := by
      unfold success predict truth
      simp only [bitValue_failure_eq_error]
    rw [hExp] at he
    apply le_of_lt
    rw [← mul_lt_mul_iff_right₀ (show (0 : ℝ) < k by exact_mod_cast hk)]
    linarith
  obtain ⟨μ,hμ⟩ := exists_strong_vote_law predict truth hWeak
  let D : Set (E → Bool) := Set.range (fun i : I => fun a : E => success a i.val)
  have hD (m : ℕ) (x : Fin m → E) (hx : GraphShatters D x) : m ≤ 2^(d+1) :=
    graphDim_dual_bound hd success hSuccess Subtype.val m x hx
  obtain ⟨votes,hv⟩ := strongApprox E μ D hD
  refine ⟨votes,fun r => ?_⟩
  have he := hv _ (show (fun a => success a r.val) ∈ D from ⟨r,rfl⟩)
  have hExp : μ.expect (fun a => bitValue (success a r.val)) +
      μ.expect (fun a => error (predict a r) (truth r)) = 1 := by
    rw [← Law.expect_add]
    unfold success predict truth
    simp only [bitValue_success_add_error,Law.expect_const]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hμr := hμ r
  change (n : ℝ)/2 < ∑ j, bitValue (success (votes j) r.val)
  have hprod := mul_le_mul_of_nonneg_left hμr hnR.le
  have hprodEq := congrArg (fun t : ℝ => (n : ℝ)*t) hExp
  push_cast at hprodEq
  linarith

private def voteLabel {X : Type} {k n : ℕ} {F : Set (X → Bool)} (hF : F.Nonempty)
    (records : Fin n → Fin k → X × Bool) (x : X) : Bool := by
  classical
  exact decide ((n : ℝ)/2 < ∑ j, bitValue (fitRecords hF (records j) x))

private theorem voteLabel_correct {X : Type} {k n : ℕ} {F : Set (X → Bool)}
    (hF : F.Nonempty) (records : Fin n → Fin k → X × Bool) (r : X × Bool)
    (hr : (n : ℝ)/2 < ∑ j, bitValue (decide (fitRecords hF (records j) r.1 = r.2))) :
    voteLabel hF records r.1 = r.2 := by
  classical
  unfold voteLabel
  cases hy : r.2
  · rw [hy] at hr
    have hs : (∑ j, bitValue (fitRecords hF (records j) r.1)) +
        (∑ j, bitValue (decide (fitRecords hF (records j) r.1 = false))) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      trans ∑ _ : Fin n, (1 : ℝ)
      · apply Finset.sum_congr rfl
        intro j _
        cases fitRecords hF (records j) r.1 <;> norm_num [bitValue]
      · simp
    simp only [decide_eq_false_iff_not]
    linarith
  · rw [hy] at hr
    have he (b : Bool) : bitValue (decide (b = true)) = bitValue b := by cases b <;> rfl
    simp only [he] at hr
    exact decide_eq_true hr

private def decodeVotes {X : Type} {F : Set (X → Bool)} (hF : F.Nonempty)
    (n k : ℕ) (M : List (X × Bool)) (x : X) : Finset Bool :=
  if hlen : M.length = n*k then
    {voteLabel hF (fun j i => M.get (Fin.cast hlen.symm (finProdFinEquiv (j,i)))) x}
  else ∅

/-- The binary finite-VC sample compression theorem, with one output label. -/
theorem binary_finiteVC_sampleCompression {X : Type} {F : Set (X → Bool)}
    (hF : BoundedGraphDim F) : Compressible (totalPartial F) 1 := by
  classical
  by_cases hNonempty : F.Nonempty
  · obtain ⟨d,hd⟩ := successClass_bounded hF
    obtain ⟨k,n,hVotes⟩ := exists_consistent_votes hNonempty d hd
    refine ⟨{ budget := n*k
              State := Unit
              finiteState := inferInstance
              decode := fun M _ => decodeVotes hNonempty n k M
              card_decode := fun M _ x => ?_
              consistent := ?_ }⟩
    · unfold decodeVotes
      split <;> simp
    · intro S hS
      by_cases hNE : S.Nonempty
      · obtain ⟨votes,hv⟩ := hVotes S hNE hS
        let M := List.ofFn (fun q : Fin (n*k) =>
          (votes (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).val)
        have hlen : M.length = n*k := List.length_ofFn
        refine ⟨M,(),hlen.le,?_,?_⟩
        · intro r hr
          obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hr
          exact (votes (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).property
        · intro r hr
          unfold decodeVotes
          rw [dif_pos hlen]
          have hGet (j : Fin n) (i : Fin k) :
              M.get (Fin.cast hlen.symm (finProdFinEquiv (j,i))) = (votes j i).val := by
            dsimp only [M]
            rw [List.get_ofFn]
            simp only [Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply]
          simp only [hGet,Finset.mem_singleton]
          exact (voteLabel_correct hNonempty _ r (hv ⟨r,hr⟩)).symm
      · exact ⟨[],(),by simp,by simp,fun r hr => False.elim (hNE ⟨r,hr⟩)⟩
  · refine ⟨{ budget := 0
              State := Unit
              finiteState := inferInstance
              decode := fun _ _ _ => ∅
              card_decode := by simp
              consistent := ?_ }⟩
    rintro S ⟨_,⟨f,hf,rfl⟩,_⟩
    exact False.elim (hNonempty ⟨f,hf⟩)

/-- For total classes over a finite alphabet, width-one PAC learnability
implies an exact width-one sample compression scheme. -/
theorem PACListLearnable.total_finite_label_exactCompression_one {X Y : Type} [Fintype Y]
    {F : Set (X → Y)} (hF : PACListLearnable (totalPartial F) 1) :
    ExactCompression (totalPartial F) 1 :=
  ⟨Nat.one_pos,total_width_one_compression_iff_binary_finiteVC.mpr
    (fun _ _ => binary_finiteVC_sampleCompression) X Y F hF,
    fun _ hv _ => hv⟩


/-- Width-one PAC learnability gives width-one compression for any total
class represented in the partial-concept interface. -/
theorem PACListLearnable.finite_label_exactCompression_one_of_total
    {X Y : Type} [Fintype Y] {H : PartialClass X Y} (hH : PACListLearnable H 1)
    (hTotal : ∀ f ∈ H, ∀ x, ∃ y, f x = some y) : ExactCompression H 1 := by
  classical
  let F : Set (X → Y) := {f | (fun x => some (f x)) ∈ H}
  have hEq : totalPartial F = H := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hf
      let g (x : X) : Y := (hTotal f hf x).choose
      have hg : (fun x => some (g x)) = f :=
        funext (fun x => (hTotal f hf x).choose_spec.symm)
      refine ⟨g,?_,hg⟩
      show (fun x => some (g x)) ∈ H
      rwa [hg]
  rw [← hEq] at hH ⊢
  exact hH.total_finite_label_exactCompression_one

/-- The exact marginal widths of a total finite-alphabet factor satisfy
the feasibility conditions for the two finite-label compression endpoints. -/
theorem ExactCompression.finite_label_marginal_feasibility
    {X Y : Type} [Fintype Y] {H : PartialClass X Y} {a k : ℕ}
    (hB : ExactCompression H a) (hK : ExactPACListWidth H k)
    (hTotal : ∀ f ∈ H, ∀ x, ∃ y, f x = some y) :
    (a = 1 ∧ k = 1) ∨ (2 ≤ k ∧ k ≤ a) := by
  by_cases hk : k = 1
  · subst k
    have hOne := hK.2.1.finite_label_exactCompression_one_of_total hTotal
    exact Or.inl ⟨Nat.le_antisymm (hB.2.2 1 Nat.one_pos hOne.2.1) hB.1,rfl⟩
  · exact Or.inr ⟨by have := hK.1; omega,
      le_of_not_gt (fun h => hK.2.2 a hB.1 h hB.2.1.pacListLearnable)⟩

end

end LeanPapers.DirectSums.Lists
