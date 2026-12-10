import A4NamedCircleTargets

/-! Finite records can be opened as actual component names on any condition. -/

open LeanPapers.DirectSums.Risk A4RationalCovers
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem circleTupleName_congr {I : Type} (n : ℕ) (f g : Fin n → Name I) {Γ : B I}
    (h : ∀ i, Γ ≤ f i =ᴮ g i) : Γ ≤ circleTupleName n f =ᴮ circleTupleName n g := by
  induction n with
  | zero => exact bSet.bv_refl
  | succ n ih => exact bSet.pair_congr (h 0) (ih _ _ (fun i => h i.succ))

theorem circleTupleName_eq_component {I : Type} (n : ℕ) (f g : Fin n → Name I) {Γ : B I}
    (h : Γ ≤ circleTupleName n f =ᴮ circleTupleName n g) : ∀ i, Γ ≤ f i =ᴮ g i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have hp := bSet.pair_eq_pair_iff.mp h
    exact Fin.cases hp.1 (ih _ _ hp.2)

theorem circleTupleName_component_mem {I : Type} (X : Name I) (n : ℕ) (f : Fin n → Name I) {Γ : B I}
    (h : Γ ≤ circleTupleName n f ∈ᴮ circleTupleCarrier X n) : ∀ i, Γ ≤ f i ∈ᴮ X := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := bSet.mem_prod_iff.mp (show Γ ≤ bSet.pair (f 0) (circleTupleName n (f ∘ Fin.succ)) ∈ᴮ
      bSet.prod X (circleTupleCarrier X n) from h)
    exact Fin.cases h₀ (ih _ h₁)

theorem circleTupleName_equality {I : Type} (n : ℕ) (f g : Fin n → Name I) :
    (circleTupleName n f =ᴮ circleTupleName n g) = ⨅ i, (f i =ᴮ g i) :=
  le_antisymm (le_iInf (circleTupleName_eq_component n f g le_rfl)) (circleTupleName_congr n f g (iInf_le _))

/-- Every member of an internal finite tuple space has component names under
the same condition, even when the record varies between forcing outcomes. -/
theorem circleTupleName_exists {I : Type} (X : Name I) (n : ℕ) (x : Name I) {Γ : B I}
    (hx : Γ ≤ x ∈ᴮ circleTupleCarrier X n) :
    ∃ f : Fin n → Name I, (Γ ≤ x =ᴮ circleTupleName n f) ∧ (∀ i, Γ ≤ f i ∈ᴮ X) := by
  induction n generalizing x with
  | zero =>
    exact ⟨Fin.elim0,bSet.bv_symm (bSet.eq_of_mem_singleton hx),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,t,ht,he⟩ := bSet.mem_prod_iff₂.mp hx
    obtain ⟨f,hf,hm⟩ := ih t ht
    let g : Fin (n+1) → Name I := Fin.cases a f
    have h0 : g 0 = a := rfl
    have ht : g ∘ Fin.succ = f := funext (fun _ => rfl)
    refine ⟨g,?_,Fin.cases ha hm⟩
    rw [circleTupleName,h0,ht]
    exact bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hf)

#print axioms circleTupleName_eq_component
#print axioms circleTupleName_exists

end A4MarkedCircle
