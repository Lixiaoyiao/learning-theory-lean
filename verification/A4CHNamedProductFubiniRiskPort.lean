import A4CHNamedIntegralGrid
import A4CHMixedRuleUpperAssembly
import A4CHNamedSectionScore

/-! Read section-integral and sublevel witnesses at the exact graph
predicates used by the learning formula. -/

open A4BooleanReal A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 900000 in
/-- A measurable score with the exact probability lookup yields the
full internal rational sublevel formula, including mixed rational names. -/
theorem namedProxyProbabilitySublevels_of_score {G : B} (d : ModelRiskCutNames B) (H : bSet B)
    (f : NamedUnitTrainingScore G d.training d.trainComplete)
    (hσ : G ≤ sigmaFamilyValue d.training d.trainComplete)
    (hRat : d.rationals = modelRationalNameCarrier B)
    (hReals : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hFun : G ≤ bSet.is_func d.testMeasure)
    (hRead : ∀ s, G ⊓ (s ∈ᴮ d.training) ≤
      bSet.pair (namedRelationSection d.testing H s) (f.value s) ∈ᴮ d.testMeasure) :
    G ≤ namedProxyProbabilitySublevels d H := by
  let p (q : bSet B) := ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
    ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓
      namedMeasuredEventBelow d q (namedRelationSection d.testing H s))
  have hx (q : ℚ) : G ≤ p (rationalTag q) := by
    let V := f.sublevel q
    have hV := f.measurable q
    have hVS := sigmaEvent_subset hσ hV
    apply le_iSup_of_le V
    refine le_inf hV (le_iInf fun s => ?_)
    let D := G ⊓ (s ∈ᴮ d.training)
    have hD : G ⊓ (s ∈ᴮ V) ≤ D := le_inf inf_le_left (bSet.mem_of_mem_subset (inf_le_left.trans hVS) inf_le_right)
    have hCmp := namedMeasuredEventBelow_of_reading d (namedRelationSection d.testing H s) (f.value s) q
      hReals hLess (inf_le_left.trans hFun : D ≤ _) (f.typed s) (hRead s)
    have hEq : G ⊓ (s ∈ᴮ V) = G ⊓ ((s ∈ᴮ d.training) ⊓
        namedMeasuredEventBelow d (rationalTag q) (namedRelationSection d.testing H s)) := by
      rw [← inf_assoc,show G ⊓ (s ∈ᴮ V) = D ⊓ (s ∈ᴮ V) from
        le_antisymm (le_inf hD inf_le_right) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)]
      exact (f.sublevelValue q s).trans hCmp.symm
    exact le_inf (deduction.mp (hEq.le.trans inf_le_right)) (deduction.mp (hEq.ge.trans inf_le_right))
  have hExt : bSet.B_ext p :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_inf
        (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_inf bSet.B_ext_const
          (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
            (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_inf bSet.B_ext_const
          (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
            (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))) (h₂ := bSet.B_ext_const)))))
  change G ≤ ⨅ q : bSet B, (q ∈ᴮ d.rationals) ⟹ p q
  rw [hRat,← bSet.bounded_forall (h_congr := hExt)]
  change G ≤ ⨅ q : ℚ, (⊤ : B) ⟹ p (rationalTag q)
  apply le_iInf
  intro q
  rw [← deduction,inf_top_eq]
  exact hx q

theorem namedScoreGridSum_congr_of_values {G : B} {S σ : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw G S σ μ) (f g : NamedUnitTrainingScore G S σ)
    (hEq : ∀ s, G ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ g.value s)
    (m : ℕ) (w : Fin (m+1) → ℚ) :
    G ≤ namedScoreGridSum f μ m w =ᴮ namedScoreGridSum g μ m w := by
  unfold namedScoreGridSum
  apply finiteWeightedCut_congr
  intro j
  apply LE.le.trans _ (law.congr _ _)
  refine le_inf le_rfl ?_
  apply namedEvent_eq_of_mem
  intro s
  let D := G ⊓ (s ∈ᴮ S)
  have hf : G ⊓ (s ∈ᴮ f.meshCell m j.val) ≤ D :=
    le_inf inf_le_left (bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j.val)) inf_le_right)
  have hg : G ⊓ (s ∈ᴮ g.meshCell m j.val) ≤ D :=
    le_inf inf_le_left (bSet.mem_of_mem_subset (le_top.trans (g.meshCell_subset m j.val)) inf_le_right)
  have hf' : G ⊓ (s ∈ᴮ f.meshCell m j.val) = D ⊓ (s ∈ᴮ f.meshCell m j.val) :=
    le_antisymm (le_inf hf inf_le_right) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have hg' : G ⊓ (s ∈ᴮ g.meshCell m j.val) = D ⊓ (s ∈ᴮ g.meshCell m j.val) :=
    le_antisymm (le_inf hg inf_le_right) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  rw [hf',hg',f.meshCell_mem_on,g.meshCell_mem_on]
  have hext :
      bSet.B_ext (fun V => (checkedCut (cutMeshValue m j.val) ⊆ᴮ V) ⊓
        (checkedCut (cutMeshValue m (j.val+1)) ⊆ᴮ V)ᶜ : bSet B → B) :=
    bSet.B_ext_inf bSet.B_ext_subset_right (bSet.B_ext_neg (h := bSet.B_ext_subset_right))
  exact le_antisymm (le_inf inf_le_left ((le_inf (inf_le_left.trans (hEq s)) inf_le_right).trans
    (hext (f.value s) (g.value s))))
    (le_inf inf_le_left ((le_inf (bSet.bv_symm (inf_le_left.trans (hEq s))) inf_le_right).trans
      (hext (g.value s) (f.value s))))

/-- Exact integration and true test graph lookups entail the upper grid
clause for any measurable score representing the same test sections. -/
theorem namedProductUpperFubini_of_section_integrals {G : B} (d : ModelRiskCutNames B) {σ : bSet B}
    {joint train : bSet B → bSet B} (law : NamedFiniteCutLaw G d.training d.trainComplete train)
    (one : G ≤ train d.training =ᴮ checkedCut 1) (hTest : G ≤ bSet.is_func d.testMeasure)
    (h : ∀ H, G ≤ H ∈ᴮ σ → ∃ f : NamedUnitTrainingScore G d.training d.trainComplete,
      (∀ s, G ⊓ (s ∈ᴮ d.training) ≤
        bSet.pair (namedRelationSection d.testing H s) (f.value s) ∈ᴮ d.testMeasure) ∧
      G ≤ f.namedIntegral train =ᴮ joint H) :
    namedProductUpperFubini (Γ := G) (d := d) (σ := σ) joint train := by
  intro H g hH hG m hm
  obtain ⟨f,hF,hI⟩ := h H hH
  have he (s : bSet B) : G ⊓ (s ∈ᴮ d.training) ≤ f.value s =ᴮ g.value s :=
    bSet.eq_of_is_func_of_eq (inf_le_left.trans hTest) bSet.bv_refl (hF s) (hG s)
  have hEq := namedScoreGridSum_congr_of_values law f g he m (fun j => cutMeshValue m (j.val+1))
  have hBound := (f.namedIntegral_grid_bounds law one m hm).trans inf_le_right
  exact bSet.bv_rw'' hEq (bSet.bv_rw'' hI hBound bSet.B_ext_subset_left) bSet.B_ext_subset_right

#print axioms namedProxyProbabilitySublevels_of_score
#print axioms namedProductUpperFubini_of_section_integrals

end A4CH
