import A4SectionRiskCuts

/-! A relabeling of the legal predictors and target sections transfers
the exact lower and upper cuts of a stage. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The arithmetic ports shared by two presentations of the same risk
experiment. -/
structure CutThresholdAgreement (G : B) (a b : ModelRiskCutNames B) : Prop where
  rationals : G ≤ a.rationals =ᴮ b.rationals
  order : G ≤ a.ratLess =ᴮ b.ratLess
  zero : G ≤ a.natZero =ᴮ b.natZero

/-- The rule transported from the first experiment to the second evaluates
the same sections after matching targets in the second experiment. -/
def RuleUpperTransport (G : B) (a b : ModelRiskCutNames B) (back : bSet B → bSet B) : Prop :=
  ∀ (D : B) (f : bSet B), D ≤ G → D ≤ a.admissible f →
    ∃ g : bSet B, (D ≤ b.admissible g) ∧
      ∀ t m q : bSet B, D ⊓ (t ∈ᴮ b.targets) ≤ biimp (a.below f (back t) m q) (b.below g t m q)

/-- A rule for the second experiment can be read as a legal rule for the
first, with the same section data at every target from the first experiment. -/
def RuleLowerTransport (G : B) (a b : ModelRiskCutNames B) (forth : bSet B → bSet B) : Prop :=
  ∀ (D : B) (g : bSet B), D ≤ G → D ≤ b.admissible g →
    ∃ f : bSet B, (D ≤ a.admissible f) ∧
      ∀ t m q : bSet B, D ⊓ (t ∈ᴮ a.targets) ≤ biimp (a.below f t m q) (b.below g (forth t) m q)

private theorem neg_of_iff_on {D a b : B} (he : D ≤ biimp a b) (h : D ≤ aᶜ) : D ≤ bᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have ha : D ⊓ b ≤ a :=
    (le_inf (inf_le_left.trans (he.trans biimp_mpr)) inf_le_right).trans bv_imp_elim
  exact (le_inf ha (inf_le_left.trans h)).trans inf_compl_eq_bot.le

private theorem mesh_nonzero_transport {D G : B} {a b : ModelRiskCutNames B}
    (h : CutThresholdAgreement G a b) (hDG : D ≤ G) (m : bSet B)
    (hm : D ≤ (m =ᴮ a.natZero)ᶜ) : D ≤ (m =ᴮ b.natZero)ᶜ :=
  (le_inf (hDG.trans h.zero) hm).trans (bSet.B_ext_neg (h := bSet.B_ext_bv_eq_right) _ _)

set_option maxHeartbeats 2200000 in
theorem riskUpperValue_le_of_transport {G : B} {a b : ModelRiskCutNames B}
    (arith : CutThresholdAgreement G a b) (back : bSet B → bSet B)
    (target : ∀ t : bSet B, G ⊓ (t ∈ᴮ b.targets) ≤ back t ∈ᴮ a.targets)
    (rules : RuleUpperTransport G a b back) (threshold : bSet B) :
    G ⊓ riskUpperValue a threshold ≤ riskUpperValue b threshold := by
  unfold riskUpperValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  let bound := (bSet.pair q threshold ∈ᴮ a.ratLess)
  let tail (f : bSet B) (t : bSet B) : B :=
    ⨅ m : bSet B, (m ∈ᴮ bSet.omega) ⟹ (((m =ᴮ a.natZero)ᶜ) ⟹ (a.below f t m q)ᶜ)
  let P (f : bSet B) : B := a.admissible f ⊓ (⨅ t : bSet B, (t ∈ᴮ a.targets) ⟹ tail f t)
  change G ⊓ ((q ∈ᴮ a.rationals) ⊓ (bound ⊓ ⨆ f, P f)) ≤ _
  rw [← inf_assoc,← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro f
  let D := ((G ⊓ (q ∈ᴮ a.rationals)) ⊓ bound) ⊓ P f
  have hDG : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
  obtain ⟨g,hg,hmatch⟩ := rules D f hDG (inf_le_right.trans inf_le_left)
  change D ≤ _
  refine le_inf (bSet.mem_congr bSet.bv_refl (hDG.trans arith.rationals)
    (inf_le_left.trans (inf_le_left.trans inf_le_right))) (le_inf
      (bSet.mem_congr bSet.bv_refl (hDG.trans arith.order) (inf_le_left.trans inf_le_right)) ?_)
  apply le_iSup_of_le g
  refine le_inf hg ?_
  apply le_iInf
  intro t
  rw [← _root_.deduction]
  apply le_iInf
  intro m
  rw [← _root_.deduction,← _root_.deduction]
  let E := ((D ⊓ (t ∈ᴮ b.targets)) ⊓ (m ∈ᴮ bSet.omega)) ⊓ ((m =ᴮ b.natZero)ᶜ)
  have hED : E ≤ D := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hET : E ≤ t ∈ᴮ b.targets := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hEzero : E ≤ (m =ᴮ a.natZero)ᶜ :=
    mesh_nonzero_transport ⟨bSet.bv_symm arith.rationals,bSet.bv_symm arith.order,bSet.bv_symm arith.zero⟩
      (hED.trans hDG) m inf_le_right
  have ha : E ≤ back t ∈ᴮ a.targets := (le_inf (hED.trans hDG) hET).trans (target t)
  have hAt : E ≤ tail f (back t) :=
    (le_inf (hED.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ (back t))))) ha).trans bv_imp_elim
  have hb := (le_inf (hAt.trans (iInf_le _ m)) (inf_le_left.trans inf_le_right)).trans bv_imp_elim
  exact neg_of_iff_on ((le_inf hED hET).trans (hmatch t m q)) ((le_inf hb hEzero).trans bv_imp_elim)

set_option maxHeartbeats 2200000 in
theorem riskLowerValue_le_of_transport {G : B} {a b : ModelRiskCutNames B}
    (arith : CutThresholdAgreement G a b) (forth : bSet B → bSet B)
    (target : ∀ t : bSet B, G ⊓ (t ∈ᴮ a.targets) ≤ forth t ∈ᴮ b.targets)
    (rules : RuleLowerTransport G a b forth) (threshold : bSet B) :
    G ⊓ riskLowerValue a threshold ≤ riskLowerValue b threshold := by
  unfold riskLowerValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  let bound := (bSet.pair threshold q ∈ᴮ a.ratLess)
  let tail (f : bSet B) : B := ⨆ t : bSet B, (t ∈ᴮ a.targets) ⊓
    (⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓ (((m =ᴮ a.natZero)ᶜ) ⊓ a.below f t m q))
  let D := G ⊓ ((q ∈ᴮ a.rationals) ⊓ (bound ⊓ (⨅ f : bSet B, a.admissible f ⟹ tail f)))
  have hDG : D ≤ G := inf_le_left
  change D ≤ _
  refine le_inf (bSet.mem_congr bSet.bv_refl (hDG.trans arith.rationals)
    (inf_le_right.trans inf_le_left)) (le_inf
      (bSet.mem_congr bSet.bv_refl (hDG.trans arith.order) (inf_le_right.trans (inf_le_right.trans inf_le_left))) ?_)
  apply le_iInf
  intro g
  rw [← _root_.deduction]
  let E := D ⊓ b.admissible g
  have hEG : E ≤ G := inf_le_left.trans hDG
  obtain ⟨f,hf,hmatch⟩ := rules E g hEG inf_le_right
  have he : E ≤ tail f := (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans
    (inf_le_right.trans (iInf_le _ f))))) hf).trans bv_imp_elim
  change E ≤ _
  refine (le_inf le_rfl he).trans ?_
  unfold tail
  rw [inf_iSup_eq']
  apply iSup_le
  intro t
  apply le_iSup_of_le (forth t)
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro m
  let F := (E ⊓ (t ∈ᴮ a.targets)) ⊓ ((m ∈ᴮ bSet.omega) ⊓ (((m =ᴮ a.natZero)ᶜ) ⊓ a.below f t m q))
  have hFE : F ≤ E := inf_le_left.trans inf_le_left
  have hFG : F ≤ G := hFE.trans hEG
  have ht : F ≤ t ∈ᴮ a.targets := inf_le_left.trans inf_le_right
  refine le_inf ((le_inf hFG ht).trans (target t)) (le_iSup_of_le m ?_)
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (mesh_nonzero_transport arith hFG m (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      ((le_inf ((le_inf hFE ht).trans ((hmatch t m q).trans biimp_mp))
        (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans bv_imp_elim))

#print axioms riskUpperValue_le_of_transport
#print axioms riskLowerValue_le_of_transport
end A4SectionRisk
