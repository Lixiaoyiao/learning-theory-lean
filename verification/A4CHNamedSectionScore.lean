import A4CHMixedRuleGridCell
import A4CHRealRatLess

/-! Read the actual measurable section probabilities as a named unit
score, patching only the designated train-null exception. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedMeasuredEventBelow_of_reading {Γ : B} (d : ModelRiskCutNames B) (E C : bSet B) (q : ℚ)
    (hReal : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hFun : Γ ≤ bSet.is_func d.testMeasure) (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B)
    (hRead : Γ ≤ bSet.pair E C ∈ᴮ d.testMeasure) :
    Γ ⊓ namedMeasuredEventBelow d (rationalTag q) E = Γ ⊓ (checkedCut q ⊆ᴮ C)ᶜ := by
  unfold namedMeasuredEventBelow
  simp only [hReal,hLess,modelRealRationalLessGraph_mem]
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    let Δ := Γ ⊓ ((p ∈ᴮ roundedCutCarrier B) ⊓ ((bSet.pair E p ∈ᴮ d.testMeasure) ⊓
      ((p ∈ᴮ roundedCutCarrier B) ⊓ (checkedCut q ⊆ᴮ p)ᶜ)))
    have he : Δ ≤ p =ᴮ C := bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_left)) (inf_le_left.trans hRead)
    exact (le_inf he (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
      ((bSet.B_ext_neg (h := bSet.B_ext_subset_right)) p C)
  · exact le_inf inf_le_left (le_iSup_of_le C (le_inf (inf_le_left.trans hC)
      (le_inf (inf_le_left.trans hRead) (le_inf (inf_le_left.trans hC) inf_le_right))))

private theorem namedBool_local_eq {D a b : B} (h : D ≤ biimp a b) :
    D ⊓ a = D ⊓ b :=
  le_antisymm (le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans biimp_mp)) inf_le_right).trans bv_imp_elim))
    (le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans biimp_mpr)) inf_le_right).trans bv_imp_elim))

private theorem namedBool_local_eq_compl {D a b : B} (h : D ⊓ a = D ⊓ b) :
    D ⊓ aᶜ = D ⊓ bᶜ := by
  have he (x : B) : D ⊓ (D ⊓ x)ᶜ = D ⊓ xᶜ := by rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← he a,← he b,h]

private theorem namedBool_local_eq_inf {D e a b : B} (he : D ≤ e) (h : D ⊓ a = D ⊓ b) :
    D ⊓ (e ⊓ a) = D ⊓ b := by rw [← inf_assoc,inf_eq_left.mpr he,h]

/-- Construct the measurable patched score using the actual test graph
and genuine strict sublevels. The value on the exceptional set is zero. -/
theorem exists_namedSectionScore {Γ : B} (d : ModelRiskCutNames B) {testNull : bSet B}
    (E : bSet B → bSet B) (N : bSet B)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (hSigma : Γ ≤ sigmaFamilyValue d.training d.trainComplete)
    (hN : Γ ≤ N ∈ᴮ d.trainComplete)
    (hReal : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hFun : Γ ≤ bSet.is_func d.testMeasure)
    (hMeas : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ E s ∈ᴮ d.testComplete)
    (hSublevel : ∀ q : ℚ, Γ ≤ ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
      ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d (rationalTag q) (E s))) :
    ∃ f : NamedUnitTrainingScore Γ d.training d.trainComplete,
      ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ bSet.pair (E s) (f.value s) ∈ᴮ d.testMeasure := by
  have hV (q : ℚ) : ∃ V : bSet B, Γ ≤ (V ∈ᴮ d.trainComplete) ⊓
      ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d (rationalTag q) (E s)) := by
    apply bSet.exists_convert (hSublevel q)
    exact bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))))
  choose V hV using hV
  let e (s : bSet B) := s ∈ᴮ N
  let D (s : bSet B) := Γ ⊓ (s ∈ᴮ d.training)
  let P (s : bSet B) := bSet.two_term_mixture (e s) (e s)ᶜ inf_compl_eq_bot (checkedCut 0) (ν.mass (E s))
  let W (q : ℚ) := if 0 < q then namedUnion₂ (V q) N else namedRelativeComplement (V q) N
  have hW (q : ℚ) : Γ ≤ W q ∈ᴮ d.trainComplete := by
    unfold W
    split_ifs
    · exact namedUnion₂_sigma hSigma ((hV q).trans inf_le_left) hN
    · exact namedEventDifference_sigma hSigma ((hV q).trans inf_le_left) hN
  have hGood (s : bSet B) : D s ⊓ (e s)ᶜ ≤ P s =ᴮ ν.mass (E s) :=
    inf_le_right.trans (bSet.mixing_lemma_two_term ..).2
  have hBad (s : bSet B) : D s ⊓ e s ≤ P s =ᴮ checkedCut 0 :=
    inf_le_right.trans (bSet.mixing_lemma_two_term ..).1
  have hFold (s : bSet B) : D s = (D s ⊓ e s) ⊔ (D s ⊓ (e s)ᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  have hMass (s : bSet B) : D s ⊓ (e s)ᶜ ≤ (ν.mass (E s) ∈ᴮ roundedCutCarrier B) ⊓
      ((checkedCut 0 ⊆ᴮ ν.mass (E s)) ⊓ (ν.mass (E s) ⊆ᴮ checkedCut 1)) := by
    have H : D s ⊓ (e s)ᶜ ≤ Γ ⊓ (E s ∈ᴮ d.testComplete) :=
      le_inf (inf_le_left.trans inf_le_left) (hMeas s)
    exact le_inf (H.trans (ν.finite.typed _)) (le_inf (H.trans (ν.finite.nonnegative _)) (H.trans (ν.finite.bounded _)))
  have hRead (s : bSet B) : D s ⊓ (e s)ᶜ ≤ bSet.pair (E s) (P s) ∈ᴮ d.testMeasure :=
    bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (hGood s))) bSet.bv_refl
      ((le_inf (inf_le_left.trans inf_le_left) (hMeas s)).trans (ν.lookup _))
  refine ⟨⟨P,W,?_,?_,?_,hW,?_⟩,hRead⟩
  · intro s
    change D s ≤ P s ∈ᴮ roundedCutCarrier B
    rw [hFold s]
    exact sup_le (bSet.mem_congr (bSet.bv_symm (hBad s)) bSet.bv_refl (le_top.trans (checkedCut_typed 0)))
      (bSet.mem_congr (bSet.bv_symm (hGood s)) bSet.bv_refl ((hMass s).trans inf_le_left))
  · intro s
    change D s ≤ checkedCut 0 ⊆ᴮ P s
    rw [hFold s]
    exact sup_le (bSet.bv_rw'' (bSet.bv_symm (hBad s)) bSet.subset_self bSet.B_ext_subset_right)
      (bSet.bv_rw'' (bSet.bv_symm (hGood s)) ((hMass s).trans (inf_le_right.trans inf_le_left)) bSet.B_ext_subset_right)
  · intro s
    change D s ≤ P s ⊆ᴮ checkedCut 1
    rw [hFold s]
    have h01 : D s ⊓ e s ≤ checkedCut 0 ⊆ᴮ checkedCut 1 := by
      rw [checkedCut_subset_checked,if_pos zero_le_one]
      exact le_top
    exact sup_le (bSet.bv_rw'' (bSet.bv_symm (hBad s)) h01 bSet.B_ext_subset_left)
      (bSet.bv_rw'' (bSet.bv_symm (hGood s)) ((hMass s).trans (inf_le_right.trans inf_le_right)) bSet.B_ext_subset_left)
  · intro q s
    change D s ⊓ (s ∈ᴮ W q) = D s ⊓ (checkedCut q ⊆ᴮ P s)ᶜ
    let A := D s ⊓ e s
    let C := D s ⊓ (e s)ᶜ
    have hAt : A ⊓ (s ∈ᴮ W q) = A ⊓ (checkedCut q ⊆ᴮ P s)ᶜ := by
      have he : A ≤ biimp (checkedCut q ⊆ᴮ P s) (checkedCut q ⊆ᴮ checkedCut 0) := by
        exact le_inf (deduction.mp ((le_inf (inf_le_left.trans (hBad s)) inf_le_right).trans
          (bSet.B_ext_subset_right (P s) (checkedCut 0))))
          (deduction.mp ((le_inf (inf_le_left.trans (bSet.bv_symm (hBad s))) inf_le_right).trans
            (bSet.B_ext_subset_right (checkedCut 0) (P s))))
      have hBad' := namedBool_local_eq_compl (namedBool_local_eq he)
      rw [hBad',checkedCut_subset_checked]
      by_cases hq : 0 < q
      · rw [if_neg (not_le.mpr hq),compl_bot,inf_top_eq,show W q = namedUnion₂ (V q) N by simp [W,hq],namedUnion₂_mem]
        exact le_antisymm inf_le_left (le_inf le_rfl (inf_le_right.trans le_sup_right))
      · rw [if_pos (le_of_not_gt hq),compl_top,inf_bot_eq,show W q = namedRelativeComplement (V q) N by simp [W,hq],namedRelativeComplement_mem]
        exact bot_unique ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot)
    have hOff : C ⊓ (s ∈ᴮ W q) = C ⊓ (checkedCut q ⊆ᴮ P s)ᶜ := by
      have hV' := namedBool_local_eq (show C ≤ biimp (s ∈ᴮ V q) ((s ∈ᴮ d.training) ⊓
        namedMeasuredEventBelow d (rationalTag q) (E s)) from
        inf_le_left.trans (inf_le_left.trans (((hV q).trans inf_le_right).trans (iInf_le _ s))))
      have hW' : C ⊓ (s ∈ᴮ W q) = C ⊓ (s ∈ᴮ V q) := by
        by_cases hq : 0 < q
        · rw [show W q = namedUnion₂ (V q) N by simp [W,hq],namedUnion₂_mem,inf_sup_left]
          have hBot : C ⊓ (s ∈ᴮ N) = ⊥ :=
            bot_unique ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot)
          rw [hBot,sup_bot_eq]
        · rw [show W q = namedRelativeComplement (V q) N by simp [W,hq],namedRelativeComplement_mem,
            ← inf_assoc,inf_right_comm,inf_eq_left.mpr (show C ≤ (s ∈ᴮ N)ᶜ from inf_le_right)]
      have hTyping : C ≤ P s ∈ᴮ roundedCutCarrier B :=
        bSet.mem_congr (bSet.bv_symm (hGood s)) bSet.bv_refl ((hMass s).trans inf_le_left)
      have hQ := namedMeasuredEventBelow_of_reading d (E s) (P s) q hReal hLess
        (inf_le_left.trans (inf_le_left.trans hFun) : C ≤ _) hTyping (hRead s)
      have hTyping : C ≤ P s ∈ᴮ roundedCutCarrier B :=
        bSet.mem_congr (bSet.bv_symm (hGood s)) bSet.bv_refl ((hMass s).trans inf_le_left)
      have hQ := namedMeasuredEventBelow_of_reading d (E s) (P s) q hReal hLess
        (inf_le_left.trans (inf_le_left.trans hFun) : C ≤ _) hTyping (hRead s)
      have hCut : C ≤ s ∈ᴮ d.training := inf_le_left.trans inf_le_right
      exact hW'.trans (hV'.trans ((namedBool_local_eq_inf hCut rfl).trans hQ))
    calc
      _ = (A ⊔ C) ⊓ (s ∈ᴮ W q) := congrArg (· ⊓ (s ∈ᴮ W q)) (hFold s)
      _ = (A ⊔ C) ⊓ (checkedCut q ⊆ᴮ P s)ᶜ := by
        simp only [inf_sup_right,hAt,hOff]
      _ = _ := congrArg (· ⊓ (checkedCut q ⊆ᴮ P s)ᶜ) (hFold s).symm

#print axioms namedMeasuredEventBelow_of_reading
#print axioms exists_namedSectionScore

end A4CH

