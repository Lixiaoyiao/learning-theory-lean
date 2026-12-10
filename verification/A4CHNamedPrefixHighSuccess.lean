import A4CHNamedPrefixScoreBridge
import A4ActualSuccessSections

/-! The one-sided prefix success implication does not require any
particular value for the fallback label. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem prefixScorePairCompatible_on_good_record {G : B} {U K Y E H L i q y : bSet B}
    (hOrd : G ≤ bSet.Ord U) (hi : G ≤ i ∈ᴮ U)
    (hq : G ≤ q ∈ᴮ K) (hy : G ≤ y ∈ᴮ Y)
    (hLi : G ≤ bSet.pair (bSet.pair i q) y ∈ᴮ L)
    (hGood : G ≤ (q ∈ᴮ namedBadUnion K i (namedPrefixIncompatibility U K Y E H L i))ᶜ) :
    ∀ j : bSet B, G ⊓ (j ∈ᴮ i) ≤ prefixScorePairCompatible E H L i j q y := by
  intro j
  rw [← compl_compl (prefixScorePairCompatible E H L i j q y),le_compl_iff_disjoint_right,
    disjoint_iff_inf_le]
  let D := (G ⊓ (j ∈ᴮ i)) ⊓ (prefixScorePairCompatible E H L i j q y)ᶜ
  have hDG : D ≤ G := inf_le_left.trans inf_le_left
  have hJ : D ≤ j ∈ᴮ i := inf_le_left.trans inf_le_right
  have hSub : D ≤ i ⊆ᴮ U :=
    (le_inf (hDG.trans (hOrd.trans (inf_le_right.trans (iInf_le _ i)))) (hDG.trans hi)).trans bv_imp_elim
  have hBad : D ≤ bSet.pair j q ∈ᴮ namedPrefixIncompatibility U K Y E H L i := by
    rw [namedPrefixIncompatibility_pair]
    exact le_inf (le_inf (bSet.mem_of_mem_subset hSub hJ) (hDG.trans hq))
      (le_iSup_of_le y (le_inf (le_inf (hDG.trans hy) (hDG.trans hLi)) inf_le_right))
  have hIn : D ≤ q ∈ᴮ namedBadUnion K i (namedPrefixIncompatibility U K Y E H L i) := by
    rw [namedBadUnion_mem]
    exact le_inf (hDG.trans hq) (le_iSup_of_le j (le_inf hJ hBad))
  exact (le_inf hIn (hDG.trans hGood)).trans inf_compl_eq_bot.le

/-- A high-score, compatible record contributes actual success to the
section-risk formula, regardless of the default label. -/
theorem namedPrefixRule_success_when_high {G : B} {S X A Y U E H L obs lab i t s x a y : bSet B}
    (fallback : bSet B → bSet B)
    (hf : ∀ v w, (v =ᴮ w) ≤ fallback v =ᴮ fallback w)
    (hOrd : G ≤ bSet.Ord U) (hi : G ≤ i ∈ᴮ U)
    (hs : G ≤ s ∈ᴮ S) (hx : G ≤ x ∈ᴮ X) (ha : G ≤ a ∈ᴮ A) (hy : G ≤ y ∈ᴮ Y)
    (ha' : G ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ obs)
    (hy' : G ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ lab)
    (hEi : G ≤ bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ E)
    (hLi : G ≤ bSet.pair (bSet.pair i (bSet.pair (bSet.pair s x) a)) y ∈ᴮ L)
    (hHigh : G ≤ bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ H)
    (hGood : G ≤ (bSet.pair (bSet.pair s x) a ∈ᴮ namedBadUnion (bSet.prod (bSet.prod S X) A) i
      (namedPrefixIncompatibility U (bSet.prod (bSet.prod S X) A) Y E H L i))ᶜ) :
    G ≤ successAtValue (namedPrefixRule (bSet.prod (bSet.prod S X) A) U Y E H L fallback) obs lab A Y t s x := by
  let q := bSet.pair (bSet.pair s x) a
  let K := bSet.prod (bSet.prod S X) A
  let e (j : bSet B) := bSet.pair j q ∈ᴮ E
  let h (j : bSet B) := bSet.pair j q ∈ᴮ H
  let l (j v : bSet B) := bSet.pair (bSet.pair j q) v ∈ᴮ L
  have hq : G ≤ q ∈ᴮ K := bSet.prod_mem (bSet.prod_mem hs hx) ha
  have hCompat := prefixScorePairCompatible_on_good_record hOrd hi hq hy hLi hGood
  have hAgree : G ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ e j ⊓ l j y) ⟹ h j := by
    apply le_iInf
    intro j
    rw [← deduction]
    let D := G ⊓ (((j ∈ᴮ i) ⊓ e j) ⊓ l j y)
    have hDG : D ≤ G := inf_le_left
    have hJ : D ≤ j ∈ᴮ i := inf_le_right.trans (inf_le_left.trans inf_le_left)
    have he : D ≤ e j := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hl : D ≤ l j y := inf_le_right.trans inf_le_right
    have hc : D ≤ (e j ⊓ l j y) ⟹ biimp (h i) (h j) :=
      ((le_inf hDG hJ).trans (hCompat j)).trans inf_le_left
    exact (le_inf ((le_inf hc (le_inf he hl)).trans bv_imp_elim |>.trans biimp_mp)
      (hDG.trans hHigh)).trans bv_imp_elim
  have hForced : G ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ e j ⊓ h j) ⟹ l j y := by
    apply le_iInf
    intro j
    rw [← deduction]
    let D := G ⊓ (((j ∈ᴮ i) ⊓ e j) ⊓ h j)
    have hDG : D ≤ G := inf_le_left
    have hJ : D ≤ j ∈ᴮ i := inf_le_right.trans (inf_le_left.trans inf_le_left)
    have he : D ≤ e j := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hh : D ≤ h j := inf_le_right.trans inf_le_right
    have hc : D ≤ (e j ⊓ h i ⊓ h j) ⟹ l j y :=
      ((le_inf hDG hJ).trans (hCompat j)).trans inf_le_right
    exact (le_inf hc (le_inf (le_inf he (hDG.trans hHigh)) hh)).trans bv_imp_elim
  let rule := namedPrefixRule K U Y E H L fallback
  have hp : G ≤ bSet.pair q y ∈ᴮ rule := by
    change G ≤ bSet.pair q y ∈ᴮ namedPrefixRule K U Y E H L fallback
    rw [namedPrefixRule_pair K U Y E H L fallback hf]
    exact le_inf (le_inf hq hy) (prefixPrediction_correct_when_high
      (eligible := e) (high := h) (label := l) bSet.B_ext_pair_mem_left (labelGraph_index_ext L q)
      bSet.B_ext_pair_mem_left hOrd hi hy hEi hLi hHigh hAgree hForced)
  unfold successAtValue
  exact le_iSup_of_le a (le_inf ha (le_iSup_of_le y (le_inf hy (le_inf (le_inf ha' hy') hp))))

#print axioms prefixScorePairCompatible_on_good_record
#print axioms namedPrefixRule_success_when_high
end A4CH

