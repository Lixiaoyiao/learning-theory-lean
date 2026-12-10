import A4CHNamedBayesPatterns
import A4CHFiniteWeightedCuts
import A4CHRationalFiniteGame

/-! Finite rational Bayes weights on the actual named equality cells,
and the pointwise bound for any compatible named decision graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

variable {Θ : Type} [Fintype Θ]

def bayesPatternWeight (π : RationalPrior Θ) (p : BayesPattern Θ) : ℚ :=
  ∑ o : Θ → Bool, ∑ i,
    if p.1 i = o ∧ p.2 i = bayesLabel (pointExperiment p.1 p.2) π.law o then π.mass i else 0

theorem bayesPatternWeight_nonnegative (π : RationalPrior Θ) (p : BayesPattern Θ) :
    0 ≤ bayesPatternWeight π p := by
  apply Finset.sum_nonneg
  intro o _
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> first | exact π.nonneg i | exact le_rfl

theorem bayesPatternWeight_cast (π : RationalPrior Θ) (p : BayesPattern Θ) :
    (bayesPatternWeight π p : ℝ) = bayesAccuracy (pointExperiment p.1 p.2) π.law := by
  unfold bayesPatternWeight bayesAccuracy score
  push_cast
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  let y := bayesLabel (pointExperiment p.1 p.2) π.law o
  change ((if p.1 i = o ∧ p.2 i = y then π.mass i else 0 : ℚ):ℝ) =
    (π.mass i:ℝ) * ((Law.point (p.1 i,p.2 i)).mass (o,y))
  by_cases h : p.1 i = o ∧ p.2 i = y
  · simp [h,Law.point]
  · have he : (o,y) ≠ (p.1 i,p.2 i) := fun e => h ⟨(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
    simp only [if_neg h,Rat.cast_zero,Law.point,if_neg he,mul_zero]

/-- Expected Bayes accuracy computed by the named joint probability law on
the canonical finite Borel partition. -/
def namedFinitePriorBayesExpectation (Z obs lab : bSet B) (target : Θ → bSet B)
    (law : bSet B → bSet B) (π : RationalPrior Θ) : bSet B :=
  finiteWeightedCut (bayesPatternWeight π) (fun p => law (namedBayesPattern Z obs lab target p))

private theorem localBit_equiv {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) (v : Bool)
    (hv : Γ ≤ if v then a else aᶜ) : Γ ≤ if v then b else bᶜ := by
  cases v
  · change Γ ≤ aᶜ at hv
    change Γ ≤ bᶜ
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [← h]
    exact (le_inf inf_le_right (inf_le_left.trans hv)).trans inf_compl_eq_bot.le
  · change Γ ≤ a at hv
    change Γ ≤ b
    exact ((le_inf le_rfl hv).trans_eq h).trans inf_le_right

omit [Fintype Θ] in
theorem namedBayesPattern_lookup_bits {Γ : B} (Z obs lab : bSet B) (target : Θ → bSet B) (p : BayesPattern Θ)
    (z : bSet B) (a y : Θ → bSet B)
    (hPat : Γ ≤ z ∈ᴮ namedBayesPattern Z obs lab target p)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) z) (a i) ∈ᴮ obs)
    (hL : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) z) (y i) ∈ᴮ lab) :
    (∀ i j, Γ ≤ if p.1 i j then (a i =ᴮ a j) else (a i =ᴮ a j)ᶜ) ∧
    (∀ i j, Γ ≤ if p.2 i j then (y i =ᴮ y j) else (y i =ᴮ y j)ᶜ) := by
  let E (q : Bool × Θ × Θ) := graphAgreementEvent Z (if q.1 then obs else lab) (target q.2.1) (target q.2.2)
  let bits (q : Bool × Θ × Θ) := if q.1 then p.1 q.2.1 q.2.2 else p.2 q.2.1 q.2.2
  have h := hPat.trans_eq (namedFiniteBooleanCell_mem Z E bits z)
  have hz : Γ ≤ z ∈ᴮ Z := h.trans inf_le_left
  have hBits (q : Bool × Θ × Θ) : Γ ≤ if bits q then (z ∈ᴮ E q) else (z ∈ᴮ E q)ᶜ :=
    h.trans (inf_le_right.trans (iInf_le (fun q => if bits q then (z ∈ᴮ E q) else (z ∈ᴮ E q)ᶜ) q))
  have hTransfer (g : bSet B) (i j : Θ) (f : Θ → bSet B) (b : Bool)
      (hF : Γ ≤ bSet.is_func g)
      (hi : Γ ≤ bSet.pair (bSet.pair (target i) z) (f i) ∈ᴮ g)
      (hj : Γ ≤ bSet.pair (bSet.pair (target j) z) (f j) ∈ᴮ g)
      (he : Γ ≤ if b then (z ∈ᴮ graphAgreementEvent Z g (target i) (target j))
        else (z ∈ᴮ graphAgreementEvent Z g (target i) (target j))ᶜ) :
      Γ ≤ if b then (f i =ᴮ f j) else (f i =ᴮ f j)ᶜ := by
    have hjoint : Γ ⊓ (z ∈ᴮ graphAgreementEvent Z g (target i) (target j)) = Γ ⊓ (f i =ᴮ f j) := by
      rw [graphAgreementEvent_mem,← inf_assoc,inf_of_le_left hz,graphAgreementValue_lookup_eq g _ _ _ _ _ hF hi hj]
    exact localBit_equiv hjoint b he
  exact ⟨fun i j => hTransfer obs i j a (p.1 i j) ho (hO i) (hO j) (hBits (true,i,j)),
    fun i j => hTransfer lab i j y (p.2 i j) hl (hL i) (hL j) (hBits (false,i,j))⟩

private theorem namedRule_output_lookup {Γ : B} (rule S X A Y s x a : bSet B)
    (hRule : Γ ≤ ruleGraphValue rule S X A Y)
    (hs : Γ ≤ s ∈ᴮ S) (hx : Γ ≤ x ∈ᴮ X) (ha : Γ ≤ a ∈ᴮ A) :
    ∃ y : bSet B, Γ ≤ bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule := by
  have hS := (le_inf (hRule.trans (inf_le_right.trans (iInf_le _ s))) hs).trans bv_imp_elim
  have hX := (le_inf (hS.trans (iInf_le _ x)) hx).trans bv_imp_elim
  have hA := (le_inf (hX.trans (iInf_le _ a)) ha).trans bv_imp_elim
  obtain ⟨y,hy⟩ := bSet.exists_convert hA (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact ⟨y,hy.trans inf_le_right⟩

private theorem numericMask_le_bayes (π : RationalPrior Θ) (p : BayesPattern Θ) (mask : Θ → Bool)
    (hConsistent : ∀ i j, mask i = true → mask j = true → p.1 i = p.1 j → p.2 i = p.2 j) :
    (∑ i, if mask i then π.mass i else 0) ≤ bayesPatternWeight π p := by
  let E := pointExperiment p.1 p.2
  let chooseLabel (o : Θ → Bool) : Θ → Bool :=
    if h : ∃ i, p.1 i = o ∧ mask i = true then p.2 h.choose else (fun _ => false)
  let R := fun o => Law.point (chooseLabel o)
  have hBound : π.law.expect (fun i => if mask i then 1 else 0) ≤ bayesAccuracy E π.law := by
    refine (π.law.expect_mono (g := accuracy E R) (fun i => ?_)).trans (average_accuracy_le_bayes E π.law R)
    by_cases hi : mask i = true
    · have hex : ∃ j, p.1 j = p.1 i ∧ mask j = true := ⟨i,rfl,hi⟩
      have he : chooseLabel (p.1 i) = p.2 i := by
        unfold chooseLabel
        rw [dif_pos hex]
        exact hConsistent hex.choose i hex.choose_spec.2 hi hex.choose_spec.1
      have hv : accuracy E R i = 1 := by
        change (Law.point (p.1 i,p.2 i)).expect (fun oy => (Law.point (chooseLabel oy.1)).mass oy.2) = 1
        rw [Law.expect_point]
        change (Law.point (chooseLabel (p.1 i))).mass (p.2 i) = 1
        rw [he]
        simp [Law.point]
      rw [if_pos hi,hv]
    · rw [if_neg hi]
      exact accuracy_nonneg E R i
  apply (Rat.cast_le (K := ℝ)).mp
  rw [bayesPatternWeight_cast]
  change _ ≤ bayesAccuracy E π.law
  refine le_trans ?_ hBound
  push_cast
  unfold Law.expect
  apply Finset.sum_le_sum
  intro i _
  cases hb : mask i <;> simp [hb,RationalPrior.law]

private theorem bit_true_of_top_equality {Γ x : B} (hΓ : Γ ≠ ⊥) (b : Bool)
    (h : Γ ≤ if b then x else xᶜ) (hx : Γ ≤ x) : b = true := by
  cases b
  · have hh : Γ ≤ xᶜ := h
    exact (hΓ (le_bot_iff.mp ((le_inf hx hh).trans inf_compl_eq_bot.le))).elim
  · rfl

set_option maxHeartbeats 1300000 in
/-- The exact posterior-mass comparison on a nonzero condition of a named
Bayes cell. Observation and output alphabets need not be finite. -/
theorem namedBayesPattern_prior_success_bound {Γ : B} (hΓ : Γ ≠ ⊥)
    (π : RationalPrior Θ) (p : BayesPattern Θ) (mask : Θ → Bool)
    (rule obs lab S X A Y s x : bSet B) (target a y : Θ → bSet B)
    (hPat : Γ ≤ bSet.pair s x ∈ᴮ namedBayesPattern (bSet.prod S X) obs lab target p)
    (hRule : Γ ≤ ruleGraphValue rule S X A Y) (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab)
    (hs : Γ ≤ s ∈ᴮ S) (hx : Γ ≤ x ∈ᴮ X)
    (ha : ∀ i, Γ ≤ a i ∈ᴮ A) (hy : ∀ i, Γ ≤ y i ∈ᴮ Y)
    (hO : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) (bSet.pair s x)) (a i) ∈ᴮ obs)
    (hL : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) (bSet.pair s x)) (y i) ∈ᴮ lab)
    (hMask : ∀ i, mask i = true → Γ ≤ successAtValue rule obs lab A Y (target i) s x) :
    (∑ i, if mask i then π.mass i else 0) ≤ bayesPatternWeight π p := by
  obtain ⟨hObits,hLbits⟩ := namedBayesPattern_lookup_bits (bSet.prod S X) obs lab target p (bSet.pair s x)
    a y hPat hObs hLab hO hL
  have hRF : Γ ≤ bSet.is_func rule := hRule.trans inf_le_left
  have hLook (i : Θ) (hi : mask i = true) :
      Γ ≤ bSet.pair (bSet.pair (bSet.pair s x) (a i)) (y i) ∈ᴮ rule := by
    obtain ⟨out,hOut⟩ := namedRule_output_lookup rule S X A Y s x (a i) hRule hs hx (ha i)
    have hEquiv := successAtValue_eq_of_graph_values rule obs lab A Y (target i) s x (a i) (y i) out
      hObs hLab hRF (ha i) (hy i) (hO i) (hL i) hOut
    have hEq := ((le_inf le_rfl (hMask i hi)).trans_eq hEquiv).trans inf_le_right
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hEq) bSet.bv_refl hOut
  apply numericMask_le_bayes
  intro i j hi hj hCode
  have hDiag : p.1 j j = true := bit_true_of_top_equality hΓ _ (hObits j j) bSet.bv_refl
  have hSame : p.1 i j = true := (congrFun hCode j).trans hDiag
  have haEq : Γ ≤ a i =ᴮ a j := by simpa only [hSame,if_true] using hObits i j
  have hYeq : Γ ≤ y i =ᴮ y j :=
    bSet.eq_of_is_func_of_eq hRF (bSet.pair_congr bSet.bv_refl haEq) (hLook i hi) (hLook j hj)
  funext k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hi
    have he : Γ ≤ y i =ᴮ y k := by simpa only [hi,if_true] using hLbits i k
    exact bit_true_of_top_equality hΓ _ (hLbits j k) (bSet.bv_trans (bSet.bv_symm hYeq) he)
  · intro hj
    have he : Γ ≤ y j =ᴮ y k := by simpa only [hj,if_true] using hLbits j k
    exact bit_true_of_top_equality hΓ _ (hLbits i k) (bSet.bv_trans hYeq he)

#print axioms bayesPatternWeight_cast
#print axioms namedBayesPattern_lookup_bits
#print axioms namedBayesPattern_prior_success_bound

end A4CH
