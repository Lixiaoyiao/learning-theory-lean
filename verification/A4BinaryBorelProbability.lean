import A4NamedProbabilitySections

/-! The internal Borel algebra of binary reals and its named probability graph. -/

open LeanPapers.DirectSums.Risk MeasureTheory Lattice Set
open scoped bSet Flypitch Classical

noncomputable section

namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)

private theorem measuredSectionFamily_subset (I : Type) :
    (⊤ : Algebra I) ≤ measuredSectionFamily I ⊆ᴮ bSet.bv_powerset (binaryCarrier I) := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro U
  rw [← deduction]
  let Γ := (⊤ : Algebra I) ⊓ (U ∈ᴮ measuredSectionFamily I)
  obtain ⟨E,hRep⟩ := measuredSectionFamily_represents (inf_le_right : Γ ≤ U ∈ᴮ measuredSectionFamily I)
  exact (le_inf (bSet.bv_symm hRep) (le_top.trans (bSet.bv_powerset_spec.mp (namedBinarySection_subset E)))).trans
    (bSet.B_ext_mem_left (namedBinarySection E.val E.property) U)

private theorem measuredSectionFamily_empty (I : Type) : (⊤ : Algebra I) ≤ (∅ : Name I) ∈ᴮ measuredSectionFamily I := by
  let E : SectionData I := ⟨∅,MeasurableSet.empty⟩
  exact bSet.mem_congr (namedBinarySection_empty I).ge bSet.bv_refl (bSet.mem_mk' (measuredSectionFamily I) E)

private theorem measuredSectionFamily_compl {I : Type} {Γ : Algebra I} {U V : Name I}
    (hU : Γ ≤ U ∈ᴮ measuredSectionFamily I) (hV : Γ ≤ A4Borel.relativeComplementValue (binaryCarrier I) U V) :
    Γ ≤ V ∈ᴮ measuredSectionFamily I := by
  obtain ⟨E,he⟩ := measuredSectionFamily_represents hU
  let F : SectionData I := ⟨E.valᶜ,E.property.compl⟩
  let P := namedBinarySection E.val E.property
  let Q := namedBinarySection F.val F.property
  have hCompl (z : Name I) : (z ∈ᴮ Q) = (z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ P)ᶜ := namedBinarySection_compl_mem E z
  have hEq (z : Name I) {Δ : Algebra I} (hd : Δ ≤ Γ) (hx : Δ ≤ z ∈ᴮ binaryCarrier I) :
      Δ ≤ biimp (z ∈ᴮ V) ((z ∈ᴮ U)ᶜ) :=
    (le_inf (hd.trans ((hV.trans inf_le_right).trans (iInf_le _ z))) hx).trans bv_imp_elim
  have hName : Γ ≤ V =ᴮ Q := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,hCompl]
      let Δ := Γ ⊓ (z ∈ᴮ V)
      have hX : Δ ≤ z ∈ᴮ binaryCarrier I := bSet.mem_of_mem_subset
        (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
      have hNot : Δ ≤ (z ∈ᴮ U)ᶜ := (le_inf ((hEq z inf_le_left hX).trans biimp_mp) inf_le_right).trans bv_imp_elim
      exact le_inf hX ((le_inf (inf_le_left.trans he) hNot).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_right) U P))
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,hCompl]
      let Δ := Γ ⊓ ((z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ P)ᶜ)
      have hX : Δ ≤ z ∈ᴮ binaryCarrier I := inf_le_right.trans inf_le_left
      have hNot : Δ ≤ (z ∈ᴮ U)ᶜ :=
        (le_inf (inf_le_left.trans (bSet.bv_symm he)) (inf_le_right.trans inf_le_right)).trans
          (bSet.B_ext_neg (h := bSet.B_ext_mem_right) P U)
      exact (le_inf ((hEq z inf_le_left hX).trans biimp_mpr) hNot).trans bv_imp_elim
  exact bSet.mem_congr (bSet.bv_symm hName) bSet.bv_refl (le_top.trans (bSet.mem_mk' (measuredSectionFamily I) F))

private theorem measuredSectionFamily_countable_union {I : Type} {Γ : Algebra I} {f U : Name I}
    (hF : Γ ≤ bSet.is_func' bSet.omega (measuredSectionFamily I) f)
    (hU : Γ ≤ A4Borel.seqUnionValue (measuredSectionFamily I) f U) : Γ ≤ U ∈ᴮ measuredSectionFamily I := by
  let N := measuredSectionFamily I
  have hAt (n : ℕ) : ∃ A : Name I, Γ ≤ (A ∈ᴮ N) ⊓ (bSet.pair (bSet.of_nat n) A ∈ᴮ f) := by
    have hf := (hF.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n))
    exact bSet.exists_convert ((le_inf hf bSet.of_nat_mem_omega).trans bv_imp_elim)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose A hA using hAt
  choose E hE using fun n => measuredSectionFamily_represents ((hA n).trans inf_le_left)
  let F : SectionData I := ⟨⋃ n, (E n).val, MeasurableSet.iUnion (fun n => (E n).property)⟩
  let Q := namedBinarySection F.val F.property
  have hQ (z : Name I) : (z ∈ᴮ Q) = ⨆ n : ℕ, z ∈ᴮ namedBinarySection (E n).val (E n).property :=
    namedBinarySection_union_mem E z
  have hSeq (z : Name I) : Γ ≤ biimp (z ∈ᴮ U) (A4CodedNull.seqUnionMemberValue f N z) := hU.trans (iInf_le _ z)
  have hEq : Γ ≤ U =ᴮ Q := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,hQ]
      let Δ := Γ ⊓ (z ∈ᴮ U)
      have hz : Δ ≤ A4CodedNull.seqUnionMemberValue f N z :=
        (le_inf (inf_le_left.trans ((hSeq z).trans biimp_mp)) inf_le_right).trans bv_imp_elim
      refine (le_inf le_rfl hz).trans ?_
      unfold A4CodedNull.seqUnionMemberValue
      rw [inf_iSup_eq']
      apply iSup_le
      intro T
      let Ξ := Δ ⊓ (((T ∈ᴮ N) ⊓ (z ∈ᴮ T)) ⊓ ⨆ i : Name I, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i T ∈ᴮ f))
      have hi : Ξ ≤ ⨆ i : Name I, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i T ∈ᴮ f) := inf_le_right.trans inf_le_right
      rw [← bSet.bounded_exists (v := (bSet.omega : Name I)) (ϕ := fun i => bSet.pair i T ∈ᴮ f)
        (h_congr := bSet.B_ext_pair_mem_left)] at hi
      simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hi
      refine (le_inf le_rfl hi).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro n
      apply le_iSup_of_le n.down
      let Ω := Ξ ⊓ (bSet.pair (bSet.of_nat n.down) T ∈ᴮ f)
      have hΓ : Ω ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
      have hSame : Ω ≤ T =ᴮ A n.down := bSet.eq_of_is_func_of_eq (hΓ.trans (hF.trans inf_le_left)) bSet.bv_refl
        inf_le_right (hΓ.trans ((hA n.down).trans inf_le_right))
      exact bSet.mem_congr bSet.bv_refl (bSet.bv_trans hSame (hΓ.trans (hE n.down)))
        (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,hQ,inf_iSup_eq']
      apply iSup_le
      intro n
      let Δ := Γ ⊓ (z ∈ᴮ namedBinarySection (E n).val (E n).property)
      have hz : Δ ≤ z ∈ᴮ A n := bSet.mem_congr bSet.bv_refl (inf_le_left.trans (bSet.bv_symm (hE n))) inf_le_right
      have hIn : Δ ≤ A4CodedNull.seqUnionMemberValue f N z := le_iSup_of_le (A n) (le_inf
        (le_inf (inf_le_left.trans ((hA n).trans inf_le_left)) hz)
        (le_iSup_of_le (bSet.of_nat n) (le_inf bSet.of_nat_mem_omega (inf_le_left.trans ((hA n).trans inf_le_right)))))
      exact (le_inf (inf_le_left.trans ((hSeq z).trans biimp_mpr)) hIn).trans bv_imp_elim
  exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (le_top.trans (bSet.mem_mk' N F))

/-- The actual family of representable events is a sigma algebra in the
random Boolean model, including countable families named in that model. -/
theorem measuredSectionFamily_sigmaFamily (I : Type) :
    (⊤ : Algebra I) ≤ A4Borel.sigmaFamilyValue (binaryCarrier I) (measuredSectionFamily I) := by
  refine le_inf (le_inf (le_inf (measuredSectionFamily_subset I) (measuredSectionFamily_empty I)) ?_) ?_
  · apply le_iInf
    intro U
    apply le_iInf
    intro V
    rw [← deduction,top_inf_eq]
    exact measuredSectionFamily_compl inf_le_left inf_le_right
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction,top_inf_eq]
    exact measuredSectionFamily_countable_union inf_le_left inf_le_right

private def coordinateSection (I : Type) (n : ℕ) : SectionData I :=
  ⟨{p | p.2 n = true}, (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp measurable_snd)⟩

def binaryBorelGenerators (I : Type) : Name I :=
  bSet.check'' (fun n : ℕ => namedBinarySection (coordinateSection I n).val (coordinateSection I n).property)

theorem binaryBorelGenerators_subset_sections (I : Type) :
    (⊤ : Algebra I) ≤ binaryBorelGenerators I ⊆ᴮ measuredSectionFamily I := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro n
  rw [← deduction]
  exact le_top.trans (bSet.mem_mk' (measuredSectionFamily I) (coordinateSection I n))

/-- The internal Borel sigma algebra generated by the bit cylinders. -/
def binaryBorel (I : Type) : Name I := A4Borel.generatedBorelName (binaryCarrier I) (binaryBorelGenerators I)

theorem binaryBorel_subset_sections (I : Type) : (⊤ : Algebra I) ≤ binaryBorel I ⊆ᴮ measuredSectionFamily I :=
  A4Borel.generatedBorelName_minimal (binaryBorelGenerators_subset_sections I) (measuredSectionFamily_sigmaFamily I)

/-- Every internally Borel event has a value in the actual named fair
section-probability graph, and the graph is single-valued. -/
theorem binaryBorelProbabilityGraph (I : Type) :
    (⊤ : Algebra I) ≤ bSet.is_func' (binaryBorel I) (bSet.bv_powerset (rationalNameCarrier I))
      (measuredSectionProbabilityGraph I) := by
  apply le_inf (measuredSectionProbabilityGraph_is_func I)
  apply le_iInf
  intro U
  rw [← deduction,top_inf_eq]
  let Γ := (U ∈ᴮ binaryBorel I)
  have hU : Γ ≤ U ∈ᴮ measuredSectionFamily I :=
    bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) le_rfl
  obtain ⟨E,hE⟩ := measuredSectionFamily_represents hU
  let p := namedBinarySectionProbability E.val E.property
  have hp : (⊤ : Algebra I) ≤ p ∈ᴮ bSet.bv_powerset (rationalNameCarrier I) :=
    bSet.bv_powerset_spec.mp (measurableRationalCutName_subset _ _)
  have hPair : Γ ≤ bSet.pair U p ∈ᴮ measuredSectionProbabilityGraph I :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hE) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (measuredSectionProbabilityGraph_mem E))
  exact le_iSup_of_le p (le_inf (le_top.trans hp) hPair)

#print axioms measuredSectionFamily_sigmaFamily
#print axioms binaryBorelProbabilityGraph

end A4Probability
