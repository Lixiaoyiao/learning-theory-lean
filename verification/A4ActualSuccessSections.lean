import A4SectionRiskFormulas
import A4GeneratedBorel

/-! The success-section formula computes an actual named set before querying its probability. -/

open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4SectionRisk

private theorem lookup_key_ext {I : Type} (graph value : Name I) (key : Name I → Name I)
    (hKey : ∀ x y : Name I, (x =ᴮ y) ≤ key x =ᴮ key y) :
    bSet.B_ext (fun x => bSet.pair (key x) value ∈ᴮ graph) := by
  intro x y
  exact bSet.mem_congr (bSet.pair_congr (inf_le_left.trans (hKey x y)) bSet.bv_refl)
    bSet.bv_refl inf_le_right

theorem successAtValue_ext_test {I : Type} (rule obs lab A Y t s : Name I) :
    bSet.B_ext (successAtValue rule obs lab A Y t s) := by
  unfold successAtValue
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (lookup_key_ext obs a (fun x => bSet.pair t (bSet.pair s x))
        (fun _ _ => bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl le_rfl)))
        (lookup_key_ext lab y (fun x => bSet.pair t (bSet.pair s x))
          (fun _ _ => bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl le_rfl))))
      (lookup_key_ext rule y (fun x => bSet.pair (bSet.pair s x) a)
        (fun _ _ => bSet.pair_congr (bSet.pair_congr bSet.bv_refl le_rfl) bSet.bv_refl))))))

/-- The set named by the successful-test predicate, formed by separation on
the actual test carrier. -/
def actualSuccessSection {I : Type} (rule obs lab A Y t s X : Name I) : Name I :=
  bSet.subset.mk (u := X) (fun i => successAtValue rule obs lab A Y t s (X.func i))

theorem actualSuccessSection_mem {I : Type} (rule obs lab A Y t s X x : Name I) :
    (x ∈ᴮ actualSuccessSection rule obs lab A Y t s X) =
      (x ∈ᴮ X) ⊓ successAtValue rule obs lab A Y t s x :=
  A4Borel.comprehension_mem_value _ _ (successAtValue_ext_test rule obs lab A Y t s) x

private theorem successAtValue_ext_training {I : Type} (rule obs lab A Y t x : Name I) :
    bSet.B_ext (fun s => successAtValue rule obs lab A Y t s x) := by
  unfold successAtValue
  have key (s u : Name I) : (s =ᴮ u) ≤ bSet.pair t (bSet.pair s x) =ᴮ bSet.pair t (bSet.pair u x) :=
    bSet.pair_congr bSet.bv_refl (bSet.pair_congr le_rfl bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (lookup_key_ext obs a (fun s => bSet.pair t (bSet.pair s x)) key)
        (lookup_key_ext lab y (fun s => bSet.pair t (bSet.pair s x)) key))
      (lookup_key_ext rule y (fun s => bSet.pair (bSet.pair s x) a)
        (fun _ _ => bSet.pair_congr (bSet.pair_congr le_rfl bSet.bv_refl) bSet.bv_refl))))))

private theorem actualSuccessSection_congr {I : Type} (rule obs lab A Y t s X t' s' : Name I)
    {Γ : LeanPapers.DirectSums.Risk.RandomRealProbabilityAlgebra I}
    (hh : ∀ x, Γ ⊓ successAtValue rule obs lab A Y t s x ≤ successAtValue rule obs lab A Y t' s' x)
    (hg : ∀ x, Γ ⊓ successAtValue rule obs lab A Y t' s' x ≤ successAtValue rule obs lab A Y t s x) :
    Γ ≤ actualSuccessSection rule obs lab A Y t s X =ᴮ actualSuccessSection rule obs lab A Y t' s' X := by
  rw [bSet.bv_eq_unfold']
  simp only [actualSuccessSection_mem]
  refine le_inf (le_iInf fun x => ?_) (le_iInf fun x => ?_)
  · rw [← deduction]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hh x))
  · rw [← deduction]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hg x))

theorem actualSuccessSection_congr_training {I : Type} (rule obs lab A Y t X : Name I) {s u : Name I}
    {Γ : LeanPapers.DirectSums.Risk.RandomRealProbabilityAlgebra I} (h : Γ ≤ s =ᴮ u) :
    Γ ≤ actualSuccessSection rule obs lab A Y t s X =ᴮ actualSuccessSection rule obs lab A Y t u X :=
  actualSuccessSection_congr rule obs lab A Y t s X t u
    (fun x => (inf_le_inf_right _ h).trans (successAtValue_ext_training rule obs lab A Y t x s u))
    (fun x => (inf_le_inf_right _ (bSet.bv_symm h)).trans (successAtValue_ext_training rule obs lab A Y t x u s))

private theorem successAtValue_ext_target {I : Type} (rule obs lab A Y s x : Name I) :
    bSet.B_ext (fun t => successAtValue rule obs lab A Y t s x) := by
  unfold successAtValue
  have key (t u : Name I) : (t =ᴮ u) ≤ bSet.pair t (bSet.pair s x) =ᴮ bSet.pair u (bSet.pair s x) :=
    bSet.pair_congr le_rfl bSet.bv_refl
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (lookup_key_ext obs a (fun t => bSet.pair t (bSet.pair s x)) key)
        (lookup_key_ext lab y (fun t => bSet.pair t (bSet.pair s x)) key))
      bSet.B_ext_const))))

theorem actualSuccessSection_congr_target {I : Type} (rule obs lab A Y s X : Name I) {t u : Name I}
    {Γ : LeanPapers.DirectSums.Risk.RandomRealProbabilityAlgebra I} (h : Γ ≤ t =ᴮ u) :
    Γ ≤ actualSuccessSection rule obs lab A Y t s X =ᴮ actualSuccessSection rule obs lab A Y u s X :=
  actualSuccessSection_congr rule obs lab A Y t s X u s
    (fun x => (inf_le_inf_right _ h).trans (successAtValue_ext_target rule obs lab A Y s x t u))
    (fun x => (inf_le_inf_right _ (bSet.bv_symm h)).trans (successAtValue_ext_target rule obs lab A Y s x u t))

theorem successSectionValue_eq_actual {I : Type} (rule obs lab A Y t s X event : Name I) :
    successSectionValue rule obs lab A Y t s X event = (event =ᴮ actualSuccessSection rule obs lab A Y t s X) := by
  let E := actualSuccessSection rule obs lab A Y t s X
  have hMem (x : Name I) : (x ∈ᴮ E) = (x ∈ᴮ X) ⊓ successAtValue rule obs lab A Y t s x :=
    actualSuccessSection_mem rule obs lab A Y t s X x
  have he : successSectionValue rule obs lab A Y t s X event =
      ⨅ x : Name I, ((x ∈ᴮ event) ⟹ (x ∈ᴮ E)) ⊓ ((x ∈ᴮ E) ⟹ (x ∈ᴮ event)) := by
    unfold successSectionValue
    simp_rw [hMem]
    rfl
  change _ = (event =ᴮ E)
  rw [he]
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_left)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_right)
  · apply le_iInf
    intro x
    exact le_inf (deduction.mp (bSet.B_ext_mem_right event E))
      (deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (bSet.B_ext_mem_right E event)))

/-- The section-probability formula performs a single graph lookup on the
canonical successful section. -/
theorem sectionProbabilityValue_actualLookup {I : Type} (rule obs lab A Y t s X D p : Name I) :
    sectionProbabilityValue rule obs lab A Y t s X D p =
      (bSet.pair (actualSuccessSection rule obs lab A Y t s X) p ∈ᴮ D) := by
  unfold sectionProbabilityValue
  simp only [successSectionValue_eq_actual]
  apply le_antisymm (iSup_le fun _ => bSet.mem_congr (bSet.pair_congr inf_le_left bSet.bv_refl)
    bSet.bv_refl inf_le_right)
  exact le_iSup_of_le _ (le_inf bSet.bv_refl le_rfl)

#print axioms successSectionValue_eq_actual
#print axioms sectionProbabilityValue_actualLookup

/-- On a condition where the observation, truth and prediction function
graphs have been evaluated, the success predicate compares their results. -/
theorem successAtValue_eq_of_graph_values {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (rule obs lab A Y t s x a y p : bSet B) {Γ : B}
    (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab) (hRule : Γ ≤ bSet.is_func rule)
    (ha : Γ ≤ a ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ Y)
    (ha' : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ obs)
    (hy' : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ lab)
    (hp : Γ ≤ bSet.pair (bSet.pair (bSet.pair s x) a) p ∈ᴮ rule) :
    Γ ⊓ successAtValue rule obs lab A Y t s x = Γ ⊓ (p =ᴮ y) := by
  let key := bSet.pair t (bSet.pair s x)
  let rk (a : bSet B) := bSet.pair (bSet.pair s x) a
  apply le_antisymm
  · rw [successAtValue,inf_iSup_eq']
    apply iSup_le
    intro a₁
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro y₁
    let Δ := (Γ ⊓ (a₁ ∈ᴮ A)) ⊓ ((y₁ ∈ᴮ Y) ⊓ (((bSet.pair key a₁ ∈ᴮ obs) ⊓ (bSet.pair key y₁ ∈ᴮ lab)) ⊓
      (bSet.pair (rk a₁) y₁ ∈ᴮ rule)))
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hA₁ : Δ ≤ a =ᴮ a₁ := bSet.eq_of_is_func_of_eq (hΓ.trans hObs) bSet.bv_refl (hΓ.trans ha')
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
    have hY₁ : Δ ≤ y₁ =ᴮ y := bSet.eq_of_is_func_of_eq (hΓ.trans hLab) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))) (hΓ.trans hy')
    have hP : Δ ≤ p =ᴮ y₁ := bSet.eq_of_is_func_of_eq (hΓ.trans hRule) (bSet.pair_congr bSet.bv_refl hA₁)
      (hΓ.trans hp) (inf_le_right.trans (inf_le_right.trans inf_le_right))
    exact le_inf hΓ (bSet.bv_trans hP hY₁)
  · apply le_inf inf_le_left
    apply le_iSup_of_le a
    refine le_inf (inf_le_left.trans ha) (le_iSup_of_le y ?_)
    refine le_inf (inf_le_left.trans hy) (le_inf (le_inf (inf_le_left.trans ha') (inf_le_left.trans hy')) ?_)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl inf_le_right) bSet.bv_refl (inf_le_left.trans hp)

#print axioms successAtValue_eq_of_graph_values

end A4SectionRisk
