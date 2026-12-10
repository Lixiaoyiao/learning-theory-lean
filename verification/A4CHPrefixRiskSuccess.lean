import A4CHPrefixMajorityConull
import A4ActualSuccessSections

/-! The first-order risk formula sees the same success as the internal
prefix majority rule once the observations and labels are looked up. -/

open Lattice A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Evaluate the exact rule-level success predicate on a conull compatible
record of a true indexed target. The predictor's rule graph is the one
provided to the section-risk formula. -/
theorem namedPrefixRule_successAt_iff {Γ : B} {S X A Y U E H L obs lab i t s x a y : bSet B}
    (fallback : bSet B → bSet B)
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ i ∈ᴮ U)
    (hs : Γ ≤ s ∈ᴮ S) (hx : Γ ≤ x ∈ᴮ X) (ha : Γ ≤ a ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ Y)
    (hF : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ bSet.prod (bSet.prod S X) A) ⟹ (fallback q ∈ᴮ Y))
    (hf : ∀ v w, (v =ᴮ w) ≤ fallback v =ᴮ fallback w)
    (hLabel : Γ ≤ bSet.is_func L) (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab)
    (ha' : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ obs)
    (hy' : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ lab)
    (hEi : Γ ≤ bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ E)
    (hLi : Γ ≤ bSet.pair (bSet.pair i (bSet.pair (bSet.pair s x) a)) y ∈ᴮ L)
    (hWrong : Γ ≤ (y =ᴮ fallback (bSet.pair (bSet.pair s x) a))ᶜ)
    (hGood : Γ ≤ (bSet.pair (bSet.pair s x) a ∈ᴮ namedBadUnion (bSet.prod (bSet.prod S X) A) i
      (namedPrefixIncompatibility U (bSet.prod (bSet.prod S X) A) Y E H L i))ᶜ) :
    Γ ≤ biimp
      (successAtValue (namedPrefixRule (bSet.prod (bSet.prod S X) A) U Y E H L fallback) obs lab A Y t s x)
      (bSet.pair i (bSet.pair (bSet.pair s x) a) ∈ᴮ H) := by
  let D := bSet.prod (bSet.prod S X) A
  let q := bSet.pair (bSet.pair s x) a
  let rule := namedPrefixRule D U Y E H L fallback
  have hq : Γ ≤ q ∈ᴮ D := bSet.prod_mem (bSet.prod_mem hs hx) ha
  have hFunction := namedPrefixRule_is_function D U Y E H L fallback hOrd hF hf hLabel
  have hRule := hFunction.trans (inf_le_left.trans inf_le_left)
  have hEx := (le_inf ((hFunction.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ q)) hq).trans bv_imp_elim
  obtain ⟨p,hp⟩ := bSet.exists_convert hEx (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  have hLookup := successAtValue_eq_of_graph_values rule obs lab A Y t s x a y p hObs hLab hRule ha hy ha' hy'
    (hp.trans inf_le_right)
  have hBridge : Γ ⊓ successAtValue rule obs lab A Y t s x = Γ ⊓ (bSet.pair q y ∈ᴮ rule) := by
    rw [hLookup]
    apply le_antisymm
    · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr bSet.bv_refl inf_le_right) bSet.bv_refl
        (inf_le_left.trans (hp.trans inf_le_right)))
    · exact le_inf inf_le_left (bSet.eq_of_is_func_of_eq (inf_le_left.trans hRule) bSet.bv_refl
        (inf_le_left.trans (hp.trans inf_le_right)) inf_le_right)
  have hc := namedPrefixRule_correct_iff fallback hf hOrd hi hq hy hEi hLi hWrong hGood
  apply le_inf
  · rw [← deduction,hBridge]
    exact (le_inf (inf_le_left.trans (hc.trans biimp_mp)) inf_le_right).trans bv_imp_elim
  · rw [← deduction]
    have hRight : Γ ⊓ (bSet.pair i q ∈ᴮ H) ≤ bSet.pair q y ∈ᴮ rule :=
      (le_inf (inf_le_left.trans (hc.trans biimp_mpr)) inf_le_right).trans bv_imp_elim
    exact (le_inf inf_le_left hRight).trans (hBridge.symm.le.trans inf_le_right)

#print axioms namedPrefixRule_successAt_iff

end A4CH
