import A4CHNamedIidSplitPatternMass

/-! Finite named cylinder masses and recoded joint cells can be compared
before inserting the Bayes coefficient table. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B]

structure SplitIidBayesMassSupport (Γ : B) (r : ℕ)
    (rect : (Fin r → BayesPattern Θ) → bSet B) (joint : BayesPattern (Fin r → Θ) → bSet B) : Prop where
  typed (q : BayesPattern (Fin r → Θ)) : Γ ≤ joint q ∈ᴮ roundedCutCarrier B
  cells (p : Fin r → BayesPattern Θ) : (∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ joint (iidBayesPattern r p)
  invalid (p : Fin r → BayesPattern Θ) : (¬∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ checkedCut 0
  missing (q : BayesPattern (Fin r → Θ)) : (¬∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) →
    Γ ≤ joint q =ᴮ checkedCut 0

variable [Fintype Θ]

set_option maxHeartbeats 1500000 in
theorem splitIidBayesMassSupport_of_readings {Γ : B} (r : ℕ) {Z ξ Z₁ obs₁ lab₁ obs lab : bSet B}
    (t : Θ → bSet B) {joint : bSet B → bSet B} (law : NamedFiniteCutLaw Γ Z ξ joint)
    (hBorel : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern Z obs lab
      (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ ξ)
    (hRead : HasNamedIidSplitPatternReadings Γ r Z obs lab
      (fun _ => Z₁) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t)) :
    SplitIidBayesMassSupport Γ r
      (fun p => joint (namedSplitPatternCylinder r Z (fun _ => Z₁) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t) p))
      (fun q => joint (namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q)) where
  typed q := (le_inf le_rfl (hBorel q)).trans (law.typed _)
  cells p hp := (le_inf le_rfl (hRead.cylinder_eq_cell p hp)).trans (law.congr _ _)
  invalid p hp := bSet.bv_trans ((le_inf le_rfl (hRead.invalid_eq_empty p hp)).trans (law.congr _ _)) law.empty
  missing q hq := bSet.bv_trans ((le_inf le_rfl (hRead.missing_eq_empty q hq)).trans (law.congr _ _)) law.empty

set_option maxHeartbeats 1400000 in
theorem SplitIidBayesMassSupport.cap {Γ : B} {r : ℕ}
    {single : BayesPattern Θ → bSet B} {rect : (Fin r → BayesPattern Θ) → bSet B}
    {joint : BayesPattern (Fin r → Θ) → bSet B}
    (support : SplitIidBayesMassSupport Γ r rect joint) (π : RationalPrior Θ)
    (hEq : ∀ p, Γ ≤ rect p =ᴮ namedIidCutProduct r (fun i => single (p i)))
    (hT : ∀ p, Γ ≤ single p ∈ᴮ roundedCutCarrier B)
    (hL : ∀ p, Γ ≤ checkedCut 0 ⊆ᴮ single p) (hU : ∀ p, Γ ≤ single p ⊆ᴮ checkedCut 1)
    {c : ℚ} (hSingle : Γ ≤ finiteWeightedCut (bayesPatternWeight π) single ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) joint ⊆ᴮ checkedCut (c^r) := by
  have hUpper : NamedRectangleUpperLaw Γ r single rect := by
    intro D hD a ha hLo p
    have he : D ≤ rect p =ᴮ namedIidCutProduct r (fun i => single (p i)) := hD.trans (hEq p)
    have hP : D ≤ namedIidCutProduct r (fun i => single (p i)) ⊆ᴮ checkedCut (∏ i, a (p i)) :=
      namedIidCutProduct_le_checked r (fun i => single (p i)) (fun i => a (p i)) (fun i => ha (p i)) (fun i => hLo (p i))
    exact bSet.bv_rw'' (bSet.bv_symm he) hP bSet.B_ext_subset_left
  have hType (p : Fin r → BayesPattern Θ) : Γ ≤ rect p ∈ᴮ roundedCutCarrier B := by
    by_cases hp : ∀ i, (p i).Valid
    · exact bSet.mem_congr (bSet.bv_symm (support.cells p hp)) bSet.bv_refl (support.typed (iidBayesPattern r p))
    · exact bSet.mem_congr (bSet.bv_symm (support.invalid p hp)) bSet.bv_refl (le_top.trans (checkedCut_typed 0))
  exact namedIidBayesExpectation_cap r π single rect joint hUpper hT hL hU
    hType support.typed support.cells support.invalid support.missing hSingle

#print axioms splitIidBayesMassSupport_of_readings
#print axioms SplitIidBayesMassSupport.cap

end A4CH
