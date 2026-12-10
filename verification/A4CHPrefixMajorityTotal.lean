import A4CHPrefixMajority

/-! The prefix majority predictor is total and single-valued on the
well-ordered indexed decision problem, including on exceptional inputs. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem earliestValue_ext (U : bSet B) {P : bSet B → B} (hP : bSet.B_ext P) :
    bSet.B_ext (earliestValue U P) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_mem_left hP)
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := bSet.B_ext_neg (h := bSet.B_ext_mem_right))))

theorem majorityCandidate_ext (U Y : bSet B) {E H : bSet B → B} {L : bSet B → bSet B → B}
    (hE : bSet.B_ext E) (hH : bSet.B_ext H) (hL : ∀ y, bSet.B_ext (fun i => L i y)) :
    bSet.B_ext (majorityCandidate U Y E H L) :=
  bSet.B_ext_inf hH (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
    (earliestValue_ext U (bSet.B_ext_inf hE (hL y)))))

private theorem earliestValue_parameter_ext (U : bSet B) {P : bSet B → bSet B → B} (i : bSet B)
    (hP : ∀ j, bSet.B_ext (P j)) : bSet.B_ext (fun q => earliestValue U (fun j => P j q) i) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const (hP i))
    (bSet.B_ext_iInf (h := fun j => bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_const (hP j))
      (h₂ := bSet.B_ext_const)))

theorem prefixPrediction_label_ext (U Y : bSet B) {E H : bSet B → B}
    {L : bSet B → bSet B → B} (f : bSet B)
    (hL : ∀ i, bSet.B_ext (L i)) : bSet.B_ext (prefixPredictionValue U Y E H L f) :=
  bSet.B_ext_sup (h₁ := bSet.B_ext_iSup (h := fun i => bSet.B_ext_inf bSet.B_ext_const
    (earliestValue_parameter_ext U i (fun j => bSet.B_ext_inf bSet.B_ext_const (hL j)))))
    (h₂ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)

theorem prefixPrediction_parameter_ext (U Y y : bSet B) {E H : bSet B → bSet B → B}
    {L : bSet B → bSet B → bSet B → B} {f : bSet B → bSet B}
    (hE : ∀ j, bSet.B_ext (E j)) (hH : ∀ j, bSet.B_ext (H j))
    (hL : ∀ j z, bSet.B_ext (fun q => L j q z))
    (hf : ∀ q r, (q =ᴮ r) ≤ f q =ᴮ f r) :
    bSet.B_ext (fun q => prefixPredictionValue U Y (fun j => E j q) (fun j => H j q)
      (fun j z => L j q z) (f q) y) := by
  let C (i q : bSet B) := majorityCandidate U Y (fun j => E j q) (fun j => H j q) (fun j z => L j q z) i
  have hC (i : bSet B) : bSet.B_ext (C i) := bSet.B_ext_inf (hH i) (bSet.B_ext_iSup (h := fun z =>
    bSet.B_ext_inf bSet.B_ext_const (earliestValue_parameter_ext U i (fun j => bSet.B_ext_inf (hE j) (hL j z)))))
  have hEq : bSet.B_ext (fun q => y =ᴮ f q) := fun q r =>
    bSet.bv_trans inf_le_right (inf_le_left.trans (hf q r))
  exact bSet.B_ext_sup
    (h₁ := bSet.B_ext_iSup (h := fun i => bSet.B_ext_inf (earliestValue_parameter_ext U i hC)
      (earliestValue_parameter_ext U i (fun j => bSet.B_ext_inf (hE j) (hL j y)))))
    (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_iSup (h := fun i =>
      bSet.B_ext_inf bSet.B_ext_const (hC i)))) hEq)

private theorem candidate_has_label {Γ : B} {U Y i : bSet B} {E H : bSet B → B}
    {L : bSet B → bSet B → B} (h : Γ ≤ earliestValue U (majorityCandidate U Y E H L) i) :
    Γ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ earliestValue U (fun j => E j ⊓ L j y) i :=
  h.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))

theorem prefixPrediction_total {Γ : B} {U Y f : bSet B} {E H : bSet B → B}
    {L : bSet B → bSet B → B} (hE : bSet.B_ext E) (hH : bSet.B_ext H)
    (hL : ∀ y, bSet.B_ext (fun i => L i y))
    (hWF : Γ ≤ bSet.epsilon_well_founded U) (hf : Γ ≤ f ∈ᴮ Y) :
    Γ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ prefixPredictionValue U Y E H L f y := by
  let C := majorityCandidate U Y E H L
  let e := ⨆ i : bSet B, (i ∈ᴮ U) ⊓ C i
  have hSplit : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hSplit]
  apply sup_le
  · have he := earliestValue_exists C (majorityCandidate_ext U Y hE hH hL) (inf_le_left.trans hWF)
      (show Γ ⊓ e ≤ e from inf_le_right)
    refine he.trans (iSup_le fun i => ?_)
    let Δ := earliestValue U C i
    have hY := candidate_has_label (show Δ ≤ earliestValue U C i from le_rfl)
    refine (le_inf le_rfl hY).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    exact le_iSup_of_le y (le_inf (inf_le_right.trans inf_le_left)
      ((le_iSup_of_le i (le_inf inf_le_left (inf_le_right.trans inf_le_right))).trans le_sup_left))
  · exact le_iSup_of_le f (le_inf (inf_le_left.trans hf)
      ((le_inf inf_le_right bSet.bv_refl).trans le_sup_right))

private theorem majorLookup_has_index {Γ : B} {U Y i : bSet B} {E H : bSet B → B}
    {L : bSet B → bSet B → B} (h : Γ ≤ earliestValue U (majorityCandidate U Y E H L) i) :
    Γ ≤ ⨆ k : bSet B, (k ∈ᴮ U) ⊓ majorityCandidate U Y E H L k :=
  le_iSup_of_le i (h.trans inf_le_left)

private theorem majorOutput_value {Γ : B} {U i y : bSet B} {E : bSet B → B}
    {L : bSet B → bSet B → B} (h : Γ ≤ earliestValue U (fun j => E j ⊓ L j y) i) : Γ ≤ L i y :=
  h.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))

theorem prefixPrediction_single {Γ : B} {U Y f y z : bSet B} {E H : bSet B → B}
    {L : bSet B → bSet B → B} (hOrd : Γ ≤ bSet.Ord U)
    (hL : ∀ y, bSet.B_ext (fun i => L i y))
    (hLabel : Γ ≤ ⨅ (i : bSet B) (a : bSet B) (b : bSet B), (L i a ⊓ L i b) ⟹ (a =ᴮ b))
    (hy : Γ ≤ prefixPredictionValue U Y E H L f y)
    (hz : Γ ≤ prefixPredictionValue U Y E H L f z) : Γ ≤ y =ᴮ z := by
  let C := majorityCandidate U Y E H L
  let e := ⨆ i : bSet B, (i ∈ᴮ U) ⊓ C i
  let M (y : bSet B) (i : bSet B) := earliestValue U C i ⊓ earliestValue U (fun j => E j ⊓ L j y) i
  have hSplit : Γ ≤ (Γ ⊓ (⨆ i : bSet B, M y i)) ⊔ (Γ ⊓ (eᶜ ⊓ (y =ᴮ f))) := by
    rw [← inf_sup_left]
    exact le_inf le_rfl hy
  refine hSplit.trans ?_
  apply sup_le
  · rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Δ := Γ ⊓ M y i
    have hC : Δ ≤ earliestValue U C i := inf_le_right.trans inf_le_left
    have hLy : Δ ≤ L i y := majorOutput_value (inf_le_right.trans inf_le_right)
    have hZ : Δ ≤ (⨆ j : bSet B, M z j) ⊔ (eᶜ ⊓ (z =ᴮ f)) := inf_le_left.trans hz
    refine (le_inf le_rfl hZ).trans ?_
    rw [inf_sup_left]
    apply sup_le
    · rw [inf_iSup_eq']
      apply iSup_le
      intro j
      let Ξ := Δ ⊓ M z j
      have hEq : Ξ ≤ i =ᴮ j := earliestValue_unique (inf_le_left.trans (inf_le_left.trans hOrd))
        (inf_le_left.trans hC) (inf_le_right.trans inf_le_left)
      have hLz : Ξ ≤ L i z := (le_inf (bSet.bv_symm hEq)
        (majorOutput_value (inf_le_right.trans inf_le_right))).trans (hL z j i)
      exact (le_inf (inf_le_left.trans (inf_le_left.trans (((hLabel.trans (iInf_le _ i)).trans (iInf_le _ y)).trans
        (iInf_le _ z)))) (le_inf (inf_le_left.trans hLy) hLz)).trans bv_imp_elim
    · exact ((le_inf (majorLookup_has_index (inf_le_left.trans hC))
        (inf_le_right.trans inf_le_left)).trans_eq inf_compl_eq_bot).trans bot_le
  · let Δ := Γ ⊓ (eᶜ ⊓ (y =ᴮ f))
    have hZ : Δ ≤ (⨆ j : bSet B, M z j) ⊔ (eᶜ ⊓ (z =ᴮ f)) := inf_le_left.trans hz
    refine (le_inf le_rfl hZ).trans ?_
    rw [inf_sup_left]
    apply sup_le
    · rw [inf_iSup_eq']
      apply iSup_le
      intro j
      exact ((le_inf (majorLookup_has_index (inf_le_right.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
    · exact bSet.bv_trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (bSet.bv_symm (inf_le_right.trans inf_le_right))

#print axioms prefixPrediction_total
#print axioms prefixPrediction_single

end A4CH
