import A4CHPrefixMajorityTotal

/-! The prefix predictor materializes as a genuine internal function graph. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedPairRelation (X Y : bSet B) (P : bSet B → bSet B → B) : bSet B :=
  bSet.subset.mk (u := bSet.prod X Y) (fun ij => P (X.func ij.1) (Y.func ij.2))

theorem namedPairRelation_mem (X Y : bSet B) (P : bSet B → bSet B → B)
    (hX : ∀ y, bSet.B_ext (fun x => P x y)) (hY : ∀ x, bSet.B_ext (P x)) (x y : bSet B) :
    (bSet.pair x y ∈ᴮ namedPairRelation X Y P) = ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ P x y := by
  unfold namedPairRelation
  apply le_antisymm
  · refine (bSet.mem_subset.mk_iff.mp le_rfl).trans ?_
    apply iSup_le
    rintro ⟨i,j⟩
    let Δ := (bSet.pair x y =ᴮ bSet.pair (X.func i) (Y.func j)) ⊓
      (P (X.func i) (Y.func j) ⊓ (X.bval i ⊓ Y.bval j))
    change Δ ≤ _
    have he := bSet.pair_eq_pair_iff.mp (show Δ ≤ bSet.pair x y =ᴮ bSet.pair (X.func i) (Y.func j) from inf_le_left)
    have hX' : Δ ≤ x ∈ᴮ X := bSet.mem_congr (bSet.bv_symm he.1) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans (bSet.mem_mk' X i))))
    have hY' : Δ ≤ y ∈ᴮ Y := bSet.mem_congr (bSet.bv_symm he.2) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (bSet.mem_mk' Y j))))
    have hP : Δ ≤ P x (Y.func j) := (le_inf (bSet.bv_symm he.1) (inf_le_right.trans inf_le_left)).trans
      (hX (Y.func j) (X.func i) x)
    exact le_inf (le_inf hX' hY') ((le_inf (bSet.bv_symm he.2) hP).trans (hY x (Y.func j) y))
  · let Δ := ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ P x y
    change Δ ≤ _
    have hx : Δ ≤ ⨆ i, X.bval i ⊓ (x =ᴮ X.func i) := by
      rw [← bSet.mem_unfold]
      exact inf_le_left.trans inf_le_left
    have hy : Δ ≤ ⨆ j, Y.bval j ⊓ (y =ᴮ Y.func j) := by
      rw [← bSet.mem_unfold]
      exact inf_le_left.trans inf_le_right
    refine (le_inf le_rfl (le_inf hx hy)).trans ?_
    simp only [inf_iSup_eq',iSup_inf_eq']
    apply iSup_le
    intro j
    apply iSup_le
    intro i
    let Ξ := Δ ⊓ ((X.bval i ⊓ (x =ᴮ X.func i)) ⊓ (Y.bval j ⊓ (y =ᴮ Y.func j)))
    change Ξ ≤ _
    have hx' : Ξ ≤ x =ᴮ X.func i := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hy' : Ξ ≤ y =ᴮ Y.func j := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hp : Ξ ≤ P (X.func i) (Y.func j) :=
      (le_inf hy' ((le_inf hx' (inf_le_left.trans inf_le_right)).trans (hX y x (X.func i)))).trans
        (hY (X.func i) y (Y.func j))
    apply bSet.mem_subset.mk_iff.mpr
    exact le_iSup_of_le (i,j) (le_inf (bSet.pair_congr hx' hy')
      (le_inf hp (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans (inf_le_right.trans inf_le_left)))))

def namedPrefixPredictionValue (U Y E H L : bSet B) (fallback : bSet B → bSet B) (q y : bSet B) : B :=
  prefixPredictionValue U Y (fun i => bSet.pair i q ∈ᴮ E) (fun i => bSet.pair i q ∈ᴮ H)
    (fun i z => bSet.pair (bSet.pair i q) z ∈ᴮ L) (fallback q) y

def namedPrefixRule (D U Y E H L : bSet B) (fallback : bSet B → bSet B) : bSet B :=
  namedPairRelation D Y (namedPrefixPredictionValue U Y E H L fallback)

private theorem labelGraph_key_ext (L i z : bSet B) :
    bSet.B_ext (fun q => bSet.pair (bSet.pair i q) z ∈ᴮ L) :=
  bSet.B_ext_term (fun p => bSet.pair p z ∈ᴮ L) (fun q => bSet.pair i q) bSet.B_ext_pair_mem_left
    (fun h => bSet.pair_congr bSet.bv_refl h)

theorem labelGraph_index_ext (L q z : bSet B) :
    bSet.B_ext (fun i => bSet.pair (bSet.pair i q) z ∈ᴮ L) :=
  bSet.B_ext_term (fun p => bSet.pair p z ∈ᴮ L) (fun i => bSet.pair i q) bSet.B_ext_pair_mem_left
    (fun h => bSet.pair_congr h bSet.bv_refl)

private theorem namedPrefixPrediction_key_ext (U Y E H L : bSet B) (fallback : bSet B → bSet B)
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r) (y : bSet B) :
    bSet.B_ext (fun q => namedPrefixPredictionValue U Y E H L fallback q y) :=
  prefixPrediction_parameter_ext U Y y (fun _ => bSet.B_ext_pair_mem_right)
    (fun _ => bSet.B_ext_pair_mem_right) (labelGraph_key_ext L) hf

theorem namedPrefixRule_pair (D U Y E H L : bSet B) (fallback : bSet B → bSet B)
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r) (q y : bSet B) :
    (bSet.pair q y ∈ᴮ namedPrefixRule D U Y E H L fallback) =
      ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ namedPrefixPredictionValue U Y E H L fallback q y :=
  namedPairRelation_mem D Y _ (namedPrefixPrediction_key_ext U Y E H L fallback hf)
    (fun q => prefixPrediction_label_ext U Y (fallback q) (fun _ => bSet.B_ext_pair_mem_right)) q y

theorem namedPrefixRule_is_function {Γ : B} (D U Y E H L : bSet B) (fallback : bSet B → bSet B)
    (hOrd : Γ ≤ bSet.Ord U)
    (hF : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ D) ⟹ (fallback q ∈ᴮ Y))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hLabel : Γ ≤ bSet.is_func L) : Γ ≤ bSet.is_function D Y (namedPrefixRule D U Y E H L fallback) := by
  let P := namedPrefixPredictionValue U Y E H L fallback
  let G := namedPrefixRule D U Y E H L fallback
  have hPair (q y : bSet B) : (bSet.pair q y ∈ᴮ G) = ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ P q y :=
    namedPrefixRule_pair D U Y E H L fallback hf q y
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro q
    apply le_iInf
    intro r
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction,hPair,hPair]
    let Ξ := (Γ ⊓ ((((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ P q y) ⊓
      (((r ∈ᴮ D) ⊓ (z ∈ᴮ Y)) ⊓ P r z))) ⊓ (q =ᴮ r)
    change Ξ ≤ y =ᴮ z
    have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
    have hy : Ξ ≤ P q y := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hz : Ξ ≤ P q z := (le_inf (bSet.bv_symm inf_le_right)
      (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
        (namedPrefixPrediction_key_ext U Y E H L fallback hf z r q)
    apply prefixPrediction_single (hΓ.trans hOrd) (labelGraph_index_ext L q) ?_ hy hz
    apply le_iInf
    intro i
    apply le_iInf
    intro a
    apply le_iInf
    intro b
    rw [← deduction]
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans (hΓ.trans hLabel)) bSet.bv_refl
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · apply le_iInf
    intro q
    rw [← deduction]
    let Δ := Γ ⊓ (q ∈ᴮ D)
    have hY : Δ ≤ fallback q ∈ᴮ Y := (le_inf (inf_le_left.trans (hF.trans (iInf_le _ q))) inf_le_right).trans
      bv_imp_elim
    have hT := prefixPrediction_total (E := fun i => bSet.pair i q ∈ᴮ E) (H := fun i => bSet.pair i q ∈ᴮ H)
      (L := fun i y => bSet.pair (bSet.pair i q) y ∈ᴮ L) bSet.B_ext_pair_mem_left bSet.B_ext_pair_mem_left
      (labelGraph_index_ext L q) (inf_le_left.trans (hOrd.trans (inf_le_left.trans inf_le_right))) hY
    refine (le_inf le_rfl hT).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    rw [hPair]
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))

/-- Specialize to the training/test decision key of the exact risk formula. -/
theorem namedPrefixRule_ruleGraphValue {Γ : B} (S X A U Y E H L : bSet B)
    (fallback : bSet B → bSet B) (hOrd : Γ ≤ bSet.Ord U)
    (hF : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ bSet.prod (bSet.prod S X) A) ⟹ (fallback q ∈ᴮ Y))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hLabel : Γ ≤ bSet.is_func L) :
    Γ ≤ ruleGraphValue (namedPrefixRule (bSet.prod (bSet.prod S X) A) U Y E H L fallback) S X A Y := by
  let D := bSet.prod (bSet.prod S X) A
  let G := namedPrefixRule D U Y E H L fallback
  have hFn := namedPrefixRule_is_function D U Y E H L fallback hOrd hF hf hLabel
  refine le_inf (hFn.trans (inf_le_left.trans inf_le_left)) ?_
  apply le_iInf
  intro s
  rw [← deduction]
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_iInf
  intro a
  rw [← deduction]
  let Δ := ((Γ ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)) ⊓ (a ∈ᴮ A)
  have hD : Δ ≤ bSet.pair (bSet.pair s x) a ∈ᴮ D := bSet.prod_mem
    (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)) inf_le_right
  exact (le_inf ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans
    ((hFn.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ (bSet.pair (bSet.pair s x) a)))) hD).trans bv_imp_elim

#print axioms namedPairRelation_mem
#print axioms namedPrefixRule_is_function
#print axioms namedPrefixRule_ruleGraphValue

end A4CH

