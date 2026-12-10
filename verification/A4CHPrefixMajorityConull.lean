import A4CHPrefixMajorityGraph

/-! Exact targetwise correctness off a single named prefix-null event.
Compatible scores are needed only for each pair under the fixed law. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def prefixScorePairCompatible (E H L i j q y : bSet B) : B :=
  let e := bSet.pair j q ∈ᴮ E
  let hi := bSet.pair i q ∈ᴮ H
  let hj := bSet.pair j q ∈ᴮ H
  let l := bSet.pair (bSet.pair j q) y ∈ᴮ L
  ((e ⊓ l) ⟹ biimp hi hj) ⊓ ((e ⊓ hi ⊓ hj) ⟹ l)

private theorem prefixScorePairCompatible_ext {E H L i : bSet B} {j q y : bSet B}
    {j' q' : bSet B} {Γ : B} (hj : Γ ≤ j =ᴮ j') (hq : Γ ≤ q =ᴮ q') :
    Γ ⊓ prefixScorePairCompatible E H L i j q y ≤ prefixScorePairCompatible E H L i j' q' y := by
  let p := bSet.pair j q
  let p' := bSet.pair j' q'
  let v := bSet.pair i q
  let v' := bSet.pair i q'
  let m := bSet.pair p y
  let m' := bSet.pair p' y
  have he : Γ ≤ p =ᴮ p' := bSet.pair_congr hj hq
  have hv : Γ ≤ v =ᴮ v' := bSet.pair_congr bSet.bv_refl hq
  have hm : Γ ≤ m =ᴮ m' := bSet.pair_congr he bSet.bv_refl
  let F (a b c : bSet B) := (((a ∈ᴮ E) ⊓ (c ∈ᴮ L)) ⟹ biimp (b ∈ᴮ H) (a ∈ᴮ H)) ⊓
    (((a ∈ᴮ E) ⊓ (b ∈ᴮ H) ⊓ (a ∈ᴮ H)) ⟹ (c ∈ᴮ L))
  have step {F₁ F₂ : bSet B → B} (h₁ : bSet.B_ext F₁) (h₂ : bSet.B_ext F₂) :
      bSet.B_ext (fun x => biimp (F₁ x) (F₂ x)) :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := h₁) (h₂ := h₂)) (bSet.B_ext_imp (h₁ := h₂) (h₂ := h₁))
  have hA (b c : bSet B) : bSet.B_ext (fun a => F a b c) :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const)
      (h₂ := step bSet.B_ext_const bSet.B_ext_mem_left))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const)
        bSet.B_ext_mem_left) (h₂ := bSet.B_ext_const))
  have hB (a c : bSet B) : bSet.B_ext (fun b => F a b c) :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := step bSet.B_ext_mem_left bSet.B_ext_const))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_left)
        bSet.B_ext_const) (h₂ := bSet.B_ext_const))
  have hC (a b : bSet B) : bSet.B_ext (F a b) :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_left)
      (h₂ := bSet.B_ext_const))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_left))
  change Γ ⊓ F p v m ≤ F p' v' m'
  have ha := (le_inf (inf_le_left.trans he) inf_le_right).trans (hA v m p p')
  have hb : Γ ⊓ F p v m ≤ F p' v' m := (le_inf (inf_le_left.trans hv) ha).trans (hB p' m v v')
  exact (le_inf (inf_le_left.trans hm) hb).trans (hC p' v' m m')

private theorem pairCompatible_index_ext (E H L i q y : bSet B) :
    bSet.B_ext (fun j => prefixScorePairCompatible E H L i j q y) :=
  fun _ _ => prefixScorePairCompatible_ext le_rfl bSet.bv_refl

private theorem pairCompatible_key_ext (E H L i j y : bSet B) :
    bSet.B_ext (fun q => prefixScorePairCompatible E H L i j q y) :=
  fun _ _ => prefixScorePairCompatible_ext bSet.bv_refl le_rfl

/-- The bad section at a predecessor contains the keys where either
score compatibility fails for the true label of the fixed target. -/
def namedPrefixIncompatibility (U D Y E H L i : bSet B) : bSet B :=
  namedPairRelation U D (fun j q =>
    ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i q) y ∈ᴮ L)) ⊓
      (prefixScorePairCompatible E H L i j q y)ᶜ)

theorem namedPrefixIncompatibility_pair (U D Y E H L i j q : bSet B) :
    (bSet.pair j q ∈ᴮ namedPrefixIncompatibility U D Y E H L i) =
      ((j ∈ᴮ U) ⊓ (q ∈ᴮ D)) ⊓
        ⨆ y : bSet B, ((y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair i q) y ∈ᴮ L)) ⊓
          (prefixScorePairCompatible E H L i j q y)ᶜ := by
  have hL (y : bSet B) : bSet.B_ext (fun x => bSet.pair (bSet.pair i x) y ∈ᴮ L) :=
    bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ L) (fun x => bSet.pair i x)
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)
  exact namedPairRelation_mem U D _
    (fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_neg (h := pairCompatible_index_ext E H L i _ _))))
    (fun _ => bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const (hL y))
      (bSet.B_ext_neg (h := pairCompatible_key_ext E H L i _ y)))) j q

/-- Exact correctness at one target's good records, using the actual
materialized decision graph. -/
theorem namedPrefixRule_correct_iff {Γ : B} {D U Y E H L i q y : bSet B}
    (fallback : bSet B → bSet B) (hf : ∀ v w, (v =ᴮ w) ≤ fallback v =ᴮ fallback w)
    (hOrd : Γ ≤ bSet.Ord U) (hi : Γ ≤ i ∈ᴮ U) (hq : Γ ≤ q ∈ᴮ D) (hy : Γ ≤ y ∈ᴮ Y)
    (hEi : Γ ≤ bSet.pair i q ∈ᴮ E) (hLi : Γ ≤ bSet.pair (bSet.pair i q) y ∈ᴮ L)
    (hWrong : Γ ≤ (y =ᴮ fallback q)ᶜ)
    (hGood : Γ ≤ (q ∈ᴮ namedBadUnion D i (namedPrefixIncompatibility U D Y E H L i))ᶜ) :
    Γ ≤ biimp (bSet.pair q y ∈ᴮ namedPrefixRule D U Y E H L fallback) (bSet.pair i q ∈ᴮ H) := by
  let e (j : bSet B) := bSet.pair j q ∈ᴮ E
  let h (j : bSet B) := bSet.pair j q ∈ᴮ H
  let l (j z : bSet B) := bSet.pair (bSet.pair j q) z ∈ᴮ L
  let P := namedPrefixPredictionValue U Y E H L fallback q y
  let G := namedPrefixRule D U Y E H L fallback
  have hC (j : bSet B) : Γ ⊓ (j ∈ᴮ i) ≤ prefixScorePairCompatible E H L i j q y := by
    let Δ := Γ ⊓ (j ∈ᴮ i)
    let c := prefixScorePairCompatible E H L i j q y
    change Δ ≤ c
    rw [← compl_compl c]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Ξ := Δ ⊓ cᶜ
    have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
    have hJ : Ξ ≤ j ∈ᴮ i := inf_le_left.trans inf_le_right
    have hSub : Ξ ≤ i ⊆ᴮ U :=
      (le_inf (hΓ.trans (hOrd.trans (inf_le_right.trans (iInf_le _ i)))) (hΓ.trans hi)).trans bv_imp_elim
    have hR : Ξ ≤ bSet.pair j q ∈ᴮ namedPrefixIncompatibility U D Y E H L i := by
      rw [namedPrefixIncompatibility_pair]
      exact le_inf (le_inf (bSet.mem_of_mem_subset hSub hJ) (hΓ.trans hq))
        (le_iSup_of_le y (le_inf (le_inf (hΓ.trans hy) (hΓ.trans hLi)) inf_le_right))
    have hIn : Ξ ≤ q ∈ᴮ namedBadUnion D i (namedPrefixIncompatibility U D Y E H L i) := by
      rw [namedBadUnion_mem]
      exact le_inf (hΓ.trans hq) (le_iSup_of_le j (le_inf hJ hR))
    exact (le_inf hIn (hΓ.trans hGood)).trans_eq inf_compl_eq_bot
  rw [namedPrefixRule_pair D U Y E H L fallback hf q y]
  apply le_inf
  · rw [← deduction]
    let Δ := Γ ⊓ (((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ P)
    have hΓ : Δ ≤ Γ := inf_le_left
    have hAgree : Δ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ e j ⊓ l j y ⊓ h j) ⟹ h i := by
      apply le_iInf
      intro j
      rw [← deduction]
      let Ξ := Δ ⊓ (((j ∈ᴮ i) ⊓ e j) ⊓ l j y ⊓ h j)
      have hc : Ξ ≤ ((e j ⊓ l j y) ⟹ biimp (h i) (h j)) :=
        (le_inf (inf_le_left.trans hΓ) (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))).trans
          ((hC j).trans inf_le_left)
      exact (le_inf (((le_inf hc (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans (inf_le_left.trans inf_le_right)))).trans bv_imp_elim).trans biimp_mpr)
        (inf_le_right.trans inf_le_right)).trans bv_imp_elim
    exact prefixPrediction_high_when_correct (U := U) (Y := Y) (i := i) (y := y) (fallback := fallback q)
      (eligible := e) (high := h) (label := l) bSet.B_ext_pair_mem_left (hΓ.trans hOrd) (hΓ.trans hi)
      (hΓ.trans hEi) (hΓ.trans hLi) (hΓ.trans hWrong) hAgree (inf_le_right.trans inf_le_right)
  · rw [← deduction]
    let Δ := Γ ⊓ h i
    have hΓ : Δ ≤ Γ := inf_le_left
    have hAgree : Δ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ e j ⊓ l j y) ⟹ h j := by
      apply le_iInf
      intro j
      rw [← deduction]
      let Ξ := Δ ⊓ (((j ∈ᴮ i) ⊓ e j) ⊓ l j y)
      have hc : Ξ ≤ ((e j ⊓ l j y) ⟹ biimp (h i) (h j)) :=
        (le_inf (inf_le_left.trans hΓ) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
          ((hC j).trans inf_le_left)
      exact (le_inf (((le_inf hc (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_right))).trans bv_imp_elim).trans biimp_mp)
        (inf_le_left.trans inf_le_right)).trans bv_imp_elim
    have hForce : Δ ≤ ⨅ j : bSet B, ((j ∈ᴮ i) ⊓ e j ⊓ h j) ⟹ l j y := by
      apply le_iInf
      intro j
      rw [← deduction]
      let Ξ := Δ ⊓ (((j ∈ᴮ i) ⊓ e j) ⊓ h j)
      have hc : Ξ ≤ ((e j ⊓ h i ⊓ h j) ⟹ l j y) :=
        (le_inf (inf_le_left.trans hΓ) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
          ((hC j).trans inf_le_right)
      exact (le_inf hc (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right))).trans bv_imp_elim
    exact le_inf (le_inf (hΓ.trans hq) (hΓ.trans hy))
      (prefixPrediction_correct_when_high (U := U) (Y := Y) (i := i) (y := y) (fallback := fallback q)
        (eligible := e) (high := h) (label := l) bSet.B_ext_pair_mem_left (labelGraph_index_ext L q)
        bSet.B_ext_pair_mem_left (hΓ.trans hOrd) (hΓ.trans hi) (hΓ.trans hy) (hΓ.trans hEi) (hΓ.trans hLi)
        inf_le_right hAgree hForce)

/-- A different named joint-law null event is allowed for each target.
This provides the maximum necessary deletion: its strict predecessors. -/
theorem omegaOne_majority_prefix_exception_null {Γ : B} {D Y E H L N i : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hi : Γ ≤ i ∈ᴮ omegaOne)
    (hBad : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ i) ⟹
      ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ⨅ q : bSet B,
        ((q ∈ᴮ D) ⊓ (bSet.pair j q ∈ᴮ namedPrefixIncompatibility omegaOne D Y E H L i)) ⟹ (q ∈ᴮ F)) :
    Γ ≤ namedBadUnion D i (namedPrefixIncompatibility omegaOne D Y E H L i) ∈ᴮ N :=
  omegaOne_prefix_badUnion_null hN hEmpty hi hBad

#print axioms namedPrefixRule_correct_iff
#print axioms omegaOne_majority_prefix_exception_null

end A4CH

