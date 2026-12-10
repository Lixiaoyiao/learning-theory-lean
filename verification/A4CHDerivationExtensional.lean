import A4CHDerivationIndexedWF

/-! Extensionality of the decoder permits mixed witnesses to be selected
by the Boolean maximum principle, before taking countable grafts. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem biimp_ext {f g : bSet B → B} (hf : bSet.B_ext f) (hg : bSet.B_ext g) :
    bSet.B_ext (fun a => biimp (f a) (g a)) :=
  bSet.B_ext_inf (bSet.B_ext_imp (h₁ := hf) (h₂ := hg)) (bSet.B_ext_imp (h₁ := hg) (h₂ := hf))

private theorem codeBit_ext (tag i j : ℕ) : bSet.B_ext (fun C : bSet B => codedDerivationBit C tag i j) :=
  bSet.B_ext_mem_right

theorem codedDerivationShape_ext : bSet.B_ext (fun C : bSet B => codedDerivationShape C) := by
  have hEq (C : bSet B) : codedDerivationShape C =
      ((C ∈ᴮ binaryReals) ⊓ indexedWellFoundedDependency (fun i => codedDerivationBit C 0 i 0)
        (fun j i => codedDerivationBit C 1 j i)) ⊓ codedDerivationBit C 0 0 0 := by
    unfold codedDerivationShape
    rw [codedWellFounded_indexed,codedDerivationUnary_mem]
  simp only [hEq]
  apply bSet.B_ext_inf _ (codeBit_ext 0 0 0)
  apply bSet.B_ext_inf bSet.B_ext_mem_left
  unfold indexedWellFoundedDependency
  exact bSet.B_ext_iInf (h := fun S =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_iInf (h := fun i =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := codeBit_ext 0 i 0)))
    (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun i =>
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun j =>
        bSet.B_ext_imp (h₁ := bSet.B_ext_const)
          (h₂ := bSet.B_ext_neg (h := codeBit_ext 1 j i))))))))

private theorem indexNode_code_ext (X generators : bSet B) (V : ℕ → bSet B → B) (i : ℕ) (x : bSet B) :
    bSet.B_ext (fun C => indexedDerivationNodeValue X generators C V i x) := by
  unfold indexedDerivationNodeValue
  dsimp only
  let η (C : bSet B) := ⨆ j : ℕ, (codedDerivationBit C 0 j 0 ⊓ codedDerivationBit C 1 j i) ⊓ V j x
  have hη : bSet.B_ext η := bSet.B_ext_iSup (h := fun j =>
    bSet.B_ext_inf (bSet.B_ext_inf (codeBit_ext 0 j 0) (codeBit_ext 1 j i)) bSet.B_ext_const)
  have hg : bSet.B_ext (fun C => codedGeneratorOutput generators C i x) :=
    bSet.B_ext_iSup (h := fun j => bSet.B_ext_inf (codeBit_ext 4 i j) bSet.B_ext_const)
  exact bSet.B_ext_sup
    (h₁ := bSet.B_ext_inf (codeBit_ext 2 i 0)
      (bSet.B_ext_inf (bSet.B_ext_inf (codeBit_ext 0 i 0) bSet.B_ext_const) hg))
    (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := codeBit_ext 2 i 0))
      (bSet.B_ext_sup (h₁ := bSet.B_ext_inf (codeBit_ext 3 i 0) (bSet.B_ext_neg (h := hη)))
        (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := codeBit_ext 3 i 0)) hη)))

private theorem indexNode_valuation_ext (X generators code : bSet B) (i : ℕ) (x : bSet B) :
    bSet.B_ext (fun F => indexedDerivationNodeValue X generators code
      (fun j => derivationBit F (bSet.of_nat j)) i x) := by
  unfold indexedDerivationNodeValue
  let η (F : bSet B) := ⨆ j : ℕ, (codedDerivationBit code 0 j 0 ⊓ codedDerivationBit code 1 j i) ⊓
    derivationBit F (bSet.of_nat j) x
  have hη : bSet.B_ext η := bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right)
  exact bSet.B_ext_sup (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_sup (h₁ := bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_neg (h := hη)))
        (h₂ := bSet.B_ext_inf bSet.B_ext_const hη)))

theorem codedDerivationEvaluation_code_ext (X generators F : bSet B) :
    bSet.B_ext (fun C => codedDerivationEvaluation X generators C F) := by
  simp only [codedDerivationEvaluation_indexed]
  exact bSet.B_ext_iInf (h := fun i => bSet.B_ext_imp (h₁ := codeBit_ext 0 i 0)
    (h₂ := bSet.B_ext_iInf (h := fun x =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := biimp_ext bSet.B_ext_const
        (indexNode_code_ext X generators _ i x)))))

theorem codedDerivationEvaluation_valuation_ext (X generators C : bSet B) :
    bSet.B_ext (fun F => codedDerivationEvaluation X generators C F) := by
  simp only [codedDerivationEvaluation_indexed]
  exact bSet.B_ext_iInf (h := fun i => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_iInf (h := fun x =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := biimp_ext bSet.B_ext_mem_right
        (indexNode_valuation_ext X generators C i x)))))

theorem namedDerivationResult_congr {Γ : B} {F G : bSet B} (X n : bSet B)
    (h : Γ ≤ F =ᴮ G) : Γ ≤ namedDerivationResult X F n =ᴮ namedDerivationResult X G n := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDerivationResult_mem,namedDerivationResult_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_mem_right F G))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDerivationResult_mem,namedDerivationResult_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans (bSet.bv_symm h)) (inf_le_right.trans inf_le_right)).trans (bSet.B_ext_mem_right G F))

theorem codedDerivationValue_code_ext (X generators A : bSet B) :
    bSet.B_ext (fun C => codedDerivationValue X generators C A) :=
  bSet.B_ext_inf codedDerivationShape_ext (bSet.B_ext_iSup (h := fun F =>
    bSet.B_ext_inf (codedDerivationEvaluation_code_ext X generators F) bSet.B_ext_const))

theorem codedDerivationValue_result_ext (X generators C : bSet B) :
    bSet.B_ext (fun A => codedDerivationValue X generators C A) :=
  bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left))

/-- Extract a single actual code and valuation, valid on the whole
given condition, from Boolean existential codedness. -/
theorem exists_codedDerivation_witness {Γ : B} {X generators A : bSet B}
    (h : Γ ≤ ⨆ C : bSet B, codedDerivationValue X generators C A) :
    ∃ C F : bSet B, Γ ≤ codedDerivationShape C ∧
      Γ ≤ codedDerivationEvaluation X generators C F ∧
      Γ ≤ A =ᴮ namedDerivationResult X F (bSet.of_nat 0) := by
  obtain ⟨C,hC⟩ := bSet.exists_convert h (codedDerivationValue_code_ext X generators A)
  have hVal : bSet.B_ext (fun F => codedDerivationEvaluation X generators C F ⊓
      (A =ᴮ namedDerivationResult X F (bSet.of_nat 0))) := by
    apply bSet.B_ext_inf (codedDerivationEvaluation_valuation_ext X generators C)
    intro F G
    exact bSet.bv_trans inf_le_right (namedDerivationResult_congr X _ inf_le_left)
  obtain ⟨F,hF⟩ := bSet.exists_convert (hC.trans inf_le_right) hVal
  exact ⟨C,F,hC.trans inf_le_left,hF.trans inf_le_left,hF.trans inf_le_right⟩

#print axioms exists_codedDerivation_witness

end A4CH
