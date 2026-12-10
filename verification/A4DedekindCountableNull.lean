import A4CompletedSections
import A4GeneratedBorel
import A4CountableRationalIntervals
import A4NamedRationalCoverGraphIntro

/-! Every internally countable set of named Dedekind cuts is outer null by
an actual rational interval graph. -/

open LeanPapers.DirectSums.Risk A4CompletedSections Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4RationalCovers

private abbrev Alg (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem dedekindCutSpace_mem_value {I : Type} (z : Name I) :
    (z ∈ᴮ dedekindCutSpace I) =
      (z ∈ᴮ bSet.bv_powerset (rationalNameCarrier I)) ⊓ rationalDedekindCutValue z :=
  A4Borel.comprehension_mem_value _ _ cut_ext z

theorem rationalCoverGraphCovers_point_ext {I : Type} (c : Name I) :
    bSet.B_ext (rationalCoverGraphCovers c) := by
  have hInterval (a b : Name I) : bSet.B_ext (namedRationalCutOpenIntervalValue a b) :=
    bSet.B_ext_inf bSet.B_ext_mem_right (bSet.B_ext_iSup (h := fun _ =>
      bSet.B_ext_inf bSet.B_ext_const
        (bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_neg (h := bSet.B_ext_mem_right)))))
  unfold rationalCoverGraphCovers
  exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun a =>
    bSet.B_ext_iSup (h := fun b => bSet.B_ext_inf bSet.B_ext_const (hInterval a b)))))

theorem sequence_rationalCoverGraph {I : Type} (Γ : Alg I) (z : ℕ → Name I)
    (hz : ∀ n, Γ ≤ rationalDedekindCutValue (z n)) :
    ∃ c : Name I, Γ ≤ rationalCoverGraphValid c ∧ ∀ n, Γ ≤ rationalCoverGraphCovers c (z n) := by
  obtain ⟨a,b,hRat,hBudget,hCovers⟩ := exists_namedCountableRationalIntervals Γ z hz
  obtain ⟨c,hValid,h⟩ := exists_rationalCoverGraph_of_namedIntervals Γ a b
    (fun k n => (hRat k n).trans inf_le_left) (fun k n => (hRat k n).trans inf_le_right) hBudget
  exact ⟨c,hValid,fun n => (le_inf le_rfl (hCovers n)).trans (h (z n))⟩

private theorem surjection_dedekindCut_outerNull {I : Type} {Γ : Alg I} (T f : Name I)
    (hT : Γ ≤ (T ⊆ᴮ dedekindCutSpace I)) (hf : Γ ≤ bSet.is_surj_onto bSet.omega T f) :
    Γ ≤ rationalOuterNullValue T := by
  have hTotal := bSet.is_total_of_is_func' (hf.trans inf_le_left)
  have hFunc : Γ ≤ bSet.is_func f := hf.trans (inf_le_left.trans inf_le_left)
  let result (n : ℕ) (w : Name I) := bSet.pair (bSet.of_nat n) w ∈ᴮ f
  have hPick (n : ℕ) : ∃ w : Name I, Γ ≤ (w ∈ᴮ T) ⊓ result n w := by
    have hi := hTotal.trans (iInf_le _ (bSet.of_nat n))
    have hex := (le_inf hi bSet.of_nat_mem_omega).trans bv_imp_elim
    exact bSet.exists_convert hex (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose selected hSel using hPick
  have hCut (n : ℕ) : Γ ≤ rationalDedekindCutValue (selected n) := by
    have hx := bSet.mem_of_mem_subset hT ((hSel n).trans inf_le_left)
    rw [dedekindCutSpace_mem_value] at hx
    exact hx.trans inf_le_right
  obtain ⟨c,hCode,hCovered⟩ := sequence_rationalCoverGraph Γ selected hCut
  refine le_iSup_of_le c (le_inf hCode (le_iInf fun z => ?_))
  rw [← deduction]
  have hRange : Γ ⊓ (z ∈ᴮ T) ≤ ⨆ i : Name I, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i z ∈ᴮ f) := by
    have hi := (hf.trans inf_le_right).trans (iInf_le _ z)
    exact (le_inf (inf_le_left.trans hi) inf_le_right).trans bv_imp_elim
  rw [← bSet.bounded_exists (v := bSet.omega) (ϕ := fun i => bSet.pair i z ∈ᴮ f)
    (h_congr := bSet.B_ext_pair_mem_left)] at hRange
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hRange
  calc
    Γ ⊓ (z ∈ᴮ T) ≤ Γ ⊓ (⨆ n : ULift ℕ, result n.down z) := le_inf inf_le_left hRange
    _ = ⨆ n : ULift ℕ, Γ ⊓ result n.down z := inf_iSup_eq'
    _ ≤ rationalCoverGraphCovers c z := by
      apply iSup_le
      intro n
      have he : Γ ⊓ result n.down z ≤ selected n.down =ᴮ z :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans hFunc) bSet.bv_refl
          (inf_le_left.trans ((hSel n.down).trans inf_le_right)) inf_le_right
      exact (le_inf he (inf_le_left.trans (hCovered n.down))).trans
        (rationalCoverGraphCovers_point_ext c (selected n.down) z)

/-- Internal countability implies genuine rational outer nullness of any
set of Dedekind cuts, including the case of an empty set. -/
theorem randomModel_countable_dedekind_outerNull {I : Type} {Γ : Alg I} (T : Name I)
    (hT : Γ ≤ (T ⊆ᴮ dedekindCutSpace I)) (h : Γ ≤ bSet.injects_into T bSet.omega) :
    Γ ≤ rationalOuterNullValue T := by
  let E := bSet.exists_mem T
  have hJoin : Γ = (Γ ⊓ E) ⊔ (Γ ⊓ Eᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  apply hJoin.le.trans
  apply sup_le
  · have hSurj := bSet.surjects_onto_of_injects_into' (inf_le_left.trans h) inf_le_right
    refine (le_inf le_rfl hSurj).trans ?_
    change (Γ ⊓ E) ⊓ (⨆ f : Name I, bSet.is_surj_onto bSet.omega T f) ≤ rationalOuterNullValue T
    rw [inf_iSup_eq']
    exact iSup_le (fun f => surjection_dedekindCut_outerNull T f
      (inf_le_left.trans (inf_le_left.trans hT)) inf_le_right)
  · let z := measurableRationalCutName (fun _ : I → ℕ → Bool => (0 : ℝ)) measurable_const
    have hz : (⊤ : Alg I) ≤ rationalDedekindCutValue z := (measurableRationalCut_isDedekind _ _).ge
    obtain ⟨c,hValid,_⟩ := sequence_rationalCoverGraph (Γ ⊓ Eᶜ) (fun _ => z) (fun _ => le_top.trans hz)
    refine le_iSup_of_le c (le_inf hValid (le_iInf fun w => ?_))
    rw [← deduction]
    have hBot : Γ ⊓ Eᶜ ⊓ (w ∈ᴮ T) ≤ Eᶜ ⊓ E :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (le_iSup (fun z => z ∈ᴮ T) w))
    rw [compl_inf_eq_bot] at hBot
    exact hBot.trans bot_le

/-- The completed probability model's null family contains every internally
countable subset of its Dedekind point carrier. -/
theorem randomModel_countable_mem_rationalNullFamily {I : Type} {Γ : Alg I} (T : Name I)
    (hT : Γ ≤ (T ⊆ᴮ dedekindCutSpace I)) (h : Γ ≤ bSet.injects_into T bSet.omega) :
    Γ ≤ (T ∈ᴮ rationalNullFamily (dedekindCutSpace I)) := by
  rw [rationalNullFamily_mem]
  exact le_inf hT (randomModel_countable_dedekind_outerNull T hT h)

#print axioms randomModel_countable_dedekind_outerNull
#print axioms randomModel_countable_mem_rationalNullFamily

end A4RationalCovers
