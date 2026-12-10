import A4CHNamedBayesEnvelope
import A4CHNamedFiniteCutLaw
import A4CHFiniteCutOrder

/-! The finite-prior Bayes bound inside a completed named test law, at a
fixed training record. The rule's successes need only have measurable
test sections. -/

open A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedTestFibre (X E s : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun i => bSet.pair s (X.func i) ∈ᴮ E)

theorem namedTestFibre_mem (X E s x : bSet B) :
    (x ∈ᴮ namedTestFibre X E s) = (x ∈ᴮ X) ⊓ (bSet.pair s x ∈ᴮ E) :=
  A4Borel.comprehension_mem_value _ _ bSet.B_ext_pair_mem_right x

private theorem namedSelectedUnion_mem {F : Type} (E : F → bSet B) (select : F → Bool) (z : bSet B) :
    (z ∈ᴮ namedIndexedUnion (fun i => if select i then E i else ∅)) =
      ⨆ i, if select i then (z ∈ᴮ E i) else ⊥ := by
  rw [namedIndexedUnion_mem]
  apply iSup_congr
  intro i
  by_cases h : select i = true
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    exact le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le

private theorem eq_selectedPieces {Γ : B} {F : Type} (X U : bSet B)
    (E : F → bSet B) (select : F → Bool)
    (hX : Γ ≤ U ⊆ᴮ X)
    (hCover : ∀ z, Γ ⊓ (z ∈ᴮ X) ≤ ⨆ i, z ∈ᴮ E i)
    (hin : ∀ z i, select i = true → Γ ⊓ (z ∈ᴮ E i) ≤ z ∈ᴮ U)
    (hoff : ∀ z i, select i = false → Γ ⊓ (z ∈ᴮ U) ⊓ (z ∈ᴮ E i) ≤ ⊥) :
    Γ ≤ U =ᴮ namedIndexedUnion (fun i => if select i then E i else ∅) := by
  apply namedSet_eq_of_pointwise_iff
  intro z
  rw [namedSelectedUnion_mem]
  apply le_antisymm
  · let Δ := Γ ⊓ (z ∈ᴮ U)
    have hC := (le_inf inf_le_left (bSet.mem_of_mem_subset (inf_le_left.trans hX) (inf_le_right : Δ ≤ z ∈ᴮ U))).trans (hCover z)
    apply le_inf inf_le_left
    refine (le_inf le_rfl hC).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    cases h : select i
    · exact (hoff z i h).trans bot_le
    · exact le_iSup_of_le i (by simpa only [h,if_true] using
        (inf_le_right : Δ ⊓ (z ∈ᴮ E i) ≤ z ∈ᴮ E i))
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    cases h : select i
    · simp only [Bool.false_eq_true,if_false,inf_bot_eq]
      exact bot_le
    · simp only [if_true]
      exact hin z i h

private theorem namedTypedLookup {Γ : B} (dom range g k : bSet B)
    (hf : Γ ≤ bSet.is_function dom range g) (hk : Γ ≤ k ∈ᴮ dom) :
    ∃ u : bSet B, (Γ ≤ u ∈ᴮ range) ∧ (Γ ≤ bSet.pair k u ∈ᴮ g) := by
  have h := (le_inf ((bSet.is_total_of_is_function hf).trans (iInf_le _ k)) hk).trans bv_imp_elim
  obtain ⟨u,hu⟩ := bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨u,hu.trans inf_le_left,hu.trans inf_le_right⟩

variable {Θ : Type} [Fintype Θ]

/-- The Bayes expectation at one training record computed from the named
test-law probabilities of the finite graph equality cells. -/
def namedBayesFibreCut (S X obs lab : bSet B) (target : Θ → bSet B) (s : bSet B)
    (testLaw : bSet B → bSet B) (π : RationalPrior Θ) : bSet B :=
  finiteWeightedCut (bayesPatternWeight π) (fun p => testLaw (namedTestFibre X
    (namedBayesPattern (bSet.prod S X) obs lab target p) s))

set_option maxHeartbeats 3000000 in
/-- Weighted targetwise test success is bounded by the Bayes cut on every
training condition where the true completed test sections are supplied. -/
theorem namedFinitePrior_testFibre_le_Bayes {Γ : B} (π : RationalPrior Θ)
    (rule obs lab T S X A Y σ s : bSet B) (target : Θ → bSet B) (μ : bSet B → bSet B)
    (hμ : NamedFiniteCutLaw Γ X σ μ)
    (hRule : Γ ≤ ruleGraphValue rule S X A Y)
    (hObs : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) A obs)
    (hLab : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y lab)
    (hs : Γ ≤ s ∈ᴮ S) (ht : ∀ i, Γ ≤ target i ∈ᴮ T)
    (hSuccess : ∀ i, Γ ≤ genericSuccessSection rule obs lab A Y (target i) s X ∈ᴮ σ)
    (hPattern : ∀ p, Γ ≤ namedTestFibre X (namedBayesPattern (bSet.prod S X) obs lab target p) s ∈ᴮ σ) :
    Γ ≤ finiteWeightedCut π.mass (fun i => μ (genericSuccessSection rule obs lab A Y (target i) s X)) ⊆ᴮ
      namedBayesFibreCut S X obs lab target s μ π := by
  let E (i : Θ) := genericSuccessSection rule obs lab A Y (target i) s X
  let F (p : BayesPattern Θ) := namedTestFibre X (namedBayesPattern (bSet.prod S X) obs lab target p) s
  let K := BayesPattern Θ × (Θ → Bool)
  let piece (k : K) := namedRelativeInter X (F k.1) (namedFiniteBooleanCell X E k.2)
  have hPiece (k : K) : Γ ≤ piece k ∈ᴮ σ :=
    namedRelativeInter_sigma hμ.sigma (hPattern k.1) (namedFiniteBooleanCell_sigma E k.2 hμ.sigma hSuccess)
  have hForbid {k l : K} (hne : k ≠ l) (x : bSet B) :
      ((x ∈ᴮ piece k) ⊓ (x ∈ᴮ piece l)) ≤ (⊥ : B) := by
    have hk : (x ∈ᴮ piece k) ≤ (x ∈ᴮ F k.1) ⊓ (x ∈ᴮ namedFiniteBooleanCell X E k.2) :=
      (namedRelativeInter_mem _ _ _ _).le.trans inf_le_right
    have hl : (x ∈ᴮ piece l) ≤ (x ∈ᴮ F l.1) ⊓ (x ∈ᴮ namedFiniteBooleanCell X E l.2) :=
      (namedRelativeInter_mem _ _ _ _).le.trans inf_le_right
    by_cases he : k.1 = l.1
    · have hne' : k.2 ≠ l.2 := fun h => hne (Prod.ext he h)
      have hd := (namedFiniteBooleanCell_disjoint X E hne').trans (iInf_le _ x)
      exact (le_inf (le_top.trans hd) (le_inf (inf_le_left.trans (hk.trans inf_le_right))
        (inf_le_right.trans (hl.trans inf_le_right)))).trans bv_imp_elim
    · have hd := (namedBayesPattern_disjoint (bSet.prod S X) obs lab target he).trans (iInf_le _ (bSet.pair s x))
      have hF (p : BayesPattern Θ) : (x ∈ᴮ F p) ≤ bSet.pair s x ∈ᴮ namedBayesPattern (bSet.prod S X) obs lab target p :=
        (namedTestFibre_mem _ _ _ _).le.trans inf_le_right
      exact (le_inf (le_top.trans hd) (le_inf (inf_le_left.trans (hk.trans (inf_le_left.trans (hF _))))
        (inf_le_right.trans (hl.trans (inf_le_left.trans (hF _)))))).trans bv_imp_elim
  have hD (k l : K) (hne : k ≠ l) : Γ ≤ namedDisjointValue (piece k) (piece l) :=
    le_iInf (fun x => deduction.mp (inf_le_right.trans (hForbid hne x)))
  have hCover (x : bSet B) : Γ ⊓ (x ∈ᴮ X) ≤ ⨆ k : K, x ∈ᴮ piece k := by
    let Δ := Γ ⊓ (x ∈ᴮ X)
    have hp : Δ ≤ ⨆ p : BayesPattern Θ, x ∈ᴮ F p := by
      have hh := (bSet.prod_mem (inf_le_left.trans hs) (inf_le_right : Δ ≤ x ∈ᴮ X)).trans_eq
        (namedBayesPattern_cover (bSet.prod S X) obs lab target (bSet.pair s x))
      simp only [F,namedTestFibre_mem]
      rw [← inf_iSup_eq']
      exact le_inf inf_le_right hh
    have hb : Δ ≤ ⨆ b : Θ → Bool, x ∈ᴮ namedFiniteBooleanCell X E b :=
      inf_le_right.trans_eq (namedFiniteBooleanCell_cover X E x)
    refine (le_inf le_rfl (le_inf hp hb)).trans ?_
    rw [iSup_inf_eq']
    simp only [inf_iSup_eq']
    apply iSup_le
    intro p
    apply iSup_le
    intro b
    apply le_iSup_of_le (p,b)
    unfold piece
    rw [namedRelativeInter_mem]
    exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hE (i : Θ) : Γ ≤ E i =ᴮ namedIndexedUnion (fun k : K => if k.2 i then piece k else ∅) := by
    refine eq_selectedPieces X (E i) piece (fun k => k.2 i) bSet.subset.mk_subset hCover ?_ ?_
    · intro x k hk
      rw [namedRelativeInter_mem,namedFiniteBooleanCell_mem]
      have hbit := iInf_le (fun j => if k.2 j then (x ∈ᴮ E j) else (x ∈ᴮ E j)ᶜ) i
      rw [if_pos hk] at hbit
      exact inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans hbit)))
    · intro x k hk
      rw [namedRelativeInter_mem,namedFiniteBooleanCell_mem]
      have hbit := iInf_le (fun j => if k.2 j then (x ∈ᴮ E j) else (x ∈ᴮ E j)ᶜ) i
      change k.2 i = false at hk
      simp only [hk,Bool.false_eq_true,if_false] at hbit
      exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans hbit))))).trans inf_compl_eq_bot.le
  have hF (p : BayesPattern Θ) : Γ ≤ F p =ᴮ namedIndexedUnion (fun k : K => if decide (k.1 = p) then piece k else ∅) := by
    refine eq_selectedPieces X (F p) piece (fun k => decide (k.1 = p)) bSet.subset.mk_subset hCover ?_ ?_
    · intro x k hk
      have he := of_decide_eq_true hk
      rw [namedRelativeInter_mem,he]
      exact inf_le_right.trans (inf_le_right.trans inf_le_left)
    · intro x k hk
      have hne : k.1 ≠ p := fun h => Bool.false_ne_true (hk.symm.trans (decide_eq_true h))
      rw [namedRelativeInter_mem]
      have hd := (namedBayesPattern_disjoint (bSet.prod S X) obs lab target hne).trans (iInf_le _ (bSet.pair s x))
      have hM (p : BayesPattern Θ) : (x ∈ᴮ F p) ≤ bSet.pair s x ∈ᴮ namedBayesPattern (bSet.prod S X) obs lab target p :=
        (namedTestFibre_mem _ _ _ _).le.trans inf_le_right
      exact (le_inf (le_top.trans hd)
        (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (hM _))))
          (inf_le_left.trans (inf_le_right.trans (hM _))))).trans bv_imp_elim
  let C (i : Θ) (k : K) : ℚ := if k.2 i then 1 else 0
  let D (p : BayesPattern Θ) (k : K) : ℚ := if k.1 = p then 1 else 0
  let M (k : K) := μ (piece k)
  have hLeft : Γ ≤ finiteWeightedCut π.mass (fun i => μ (E i)) =ᴮ nestedWeightedCut π.mass C M := by
    apply finiteWeightedCut_congr
    intro i
    exact bSet.bv_trans ((le_inf le_rfl (hE i)).trans (hμ.congr _ _))
      (namedFiniteCutLaw_union_mask hμ piece (fun k => k.2 i) hPiece hD)
  have hRight : Γ ≤ namedBayesFibreCut S X obs lab target s μ π =ᴮ nestedWeightedCut (bayesPatternWeight π) D M := by
    apply finiteWeightedCut_congr
    intro p
    have h := bSet.bv_trans ((le_inf le_rfl (hF p)).trans (hμ.congr _ _))
      (namedFiniteCutLaw_union_mask hμ piece (fun k => decide (k.1 = p)) hPiece hD)
    simpa only [D,decide_eq_true_eq] using h
  have hCoeffs (k : K) : (∑ i, π.mass i * C i k) ≤ (∑ p, bayesPatternWeight π p * D p k) ∨ Γ ≤ M k =ᴮ checkedCut 0 := by
    have h1 : (∑ i, π.mass i * C i k) = ∑ i, if k.2 i then π.mass i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold C
      split_ifs <;> simp
    have h2 : (∑ p, bayesPatternWeight π p * D p k) = bayesPatternWeight π k.1 := by
      rw [Finset.sum_eq_single k.1]
      · simp [D]
      · intro p _ hn
        simp [D,Ne.symm hn]
      · simp
    rw [h1,h2]
    by_cases h : (∑ i, if k.2 i then π.mass i else 0) ≤ bayesPatternWeight π k.1
    · exact Or.inl h
    · apply Or.inr
      have he : Γ ≤ piece k =ᴮ (∅ : bSet B) := by
        apply bSet.subset_ext _ bSet.empty_subset
        rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction]
        let Δ := Γ ⊓ (x ∈ᴮ piece k)
        by_cases hz : Δ = ⊥
        · change Δ ≤ _
          rw [hz]
          exact bot_le
        have hMem := (inf_le_right : Δ ≤ x ∈ᴮ piece k).trans_eq (namedRelativeInter_mem _ _ _ _)
        have hx : Δ ≤ x ∈ᴮ X := hMem.trans inf_le_left
        have hPat : Δ ≤ bSet.pair s x ∈ᴮ namedBayesPattern (bSet.prod S X) obs lab target k.1 :=
          (hMem.trans (inf_le_right.trans inf_le_left)).trans ((namedTestFibre_mem _ _ _ _).le.trans inf_le_right)
        let key (i : Θ) := bSet.pair (target i) (bSet.pair s x)
        have hk (i : Θ) : Δ ≤ key i ∈ᴮ bSet.prod T (bSet.prod S X) :=
          bSet.prod_mem (inf_le_left.trans (ht i)) (bSet.prod_mem (inf_le_left.trans hs) hx)
        choose a ha hO using fun i => namedTypedLookup _ _ obs (key i) (inf_le_left.trans hObs) (hk i)
        choose y hy hL using fun i => namedTypedLookup _ _ lab (key i) (inf_le_left.trans hLab) (hk i)
        have hMask (i : Θ) (hi : k.2 i = true) :
            Δ ≤ successAtValue rule obs lab A Y (target i) s x := by
          have hM := (hMem.trans (inf_le_right.trans inf_le_right)).trans_eq
            (namedFiniteBooleanCell_mem X E k.2 x)
          have hbit := iInf_le (fun j => if k.2 j then (x ∈ᴮ E j) else (x ∈ᴮ E j)ᶜ) i
          rw [if_pos hi] at hbit
          exact (hM.trans (inf_le_right.trans hbit)).trans
            ((genericSuccessSection_mem _ _ _ _ _ _ _ _ _).le.trans inf_le_right)
        exact False.elim (h (namedBayesPattern_prior_success_bound hz π k.1 k.2 rule obs lab S X A Y s x target a y hPat
          (inf_le_left.trans hRule) (inf_le_left.trans (hObs.trans (inf_le_left.trans inf_le_left)))
          (inf_le_left.trans (hLab.trans (inf_le_left.trans inf_le_left))) (inf_le_left.trans hs) hx ha hy hO hL hMask))
      exact bSet.bv_trans ((le_inf le_rfl he).trans (hμ.congr _ _)) hμ.empty
  have hCmp := nestedWeightedCut_le_of_coefficients π.mass (bayesPatternWeight π) C D M π.nonneg
    (bayesPatternWeight_nonnegative π)
    (fun i k => by unfold C; split_ifs <;> norm_num)
    (fun p k => by unfold D; split_ifs <;> norm_num)
    (fun k => (le_inf le_rfl (hPiece k)).trans (hμ.typed _))
    (fun k => (le_inf le_rfl (hPiece k)).trans (hμ.nonnegative _)) hCoeffs
  have hFinal : Γ ≤ finiteWeightedCut π.mass (fun i => μ (E i)) ⊆ᴮ nestedWeightedCut (bayesPatternWeight π) D M :=
    bSet.bv_rw'' (bSet.bv_symm hLeft) hCmp bSet.B_ext_subset_left
  exact bSet.bv_rw'' (bSet.bv_symm hRight) hFinal bSet.B_ext_subset_right

#print axioms namedFinitePrior_testFibre_le_Bayes

end A4CH
