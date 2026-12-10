import A4CHNamedCompletionSigma
import A4CHNamedLawNullPatch

/-! Canonical measure values on the named completion. The selected value
agrees with every Borel representative, and equality is local to the
Boolean condition. -/

open Lattice A4Borel A4CodedNull A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedBorelZero_union₂ {G D : B} {X σ graph nulls E F : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G)
    (hE : D ≤ E ∈ᴮ σ) (hF : D ≤ F ∈ᴮ σ)
    (h₀E : D ≤ μ.mass E =ᴮ checkedCut 0) (h₀F : D ≤ μ.mass F =ᴮ checkedCut 0) :
    D ≤ μ.mass (namedUnion₂ E F) =ᴮ checkedCut 0 := by
  let A (n : ℕ) := if n=0 then E else F
  have hA (n : ℕ) : D ≤ A n ∈ᴮ σ := by by_cases hn : n=0 <;> simp [A,hn,hE,hF]
  have h₀ (n : ℕ) : D ≤ μ.mass (A n) =ᴮ checkedCut 0 := by by_cases hn : n=0 <;> simp [A,hn,h₀E,h₀F]
  have he : D ≤ namedUnion₂ E F =ᴮ namedIndexedUnion A := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedUnion₂_mem,namedIndexedUnion_mem]
    apply congrArg (D ⊓ ·)
    apply le_antisymm
    · exact sup_le (le_iSup_of_le 0 (by simp [A])) (le_iSup_of_le 1 (by simp [A]))
    · exact iSup_le fun n => by by_cases hn : n=0 <;> simp [A,hn]
  exact bSet.bv_trans ((le_inf hDG he).trans (μ.finite.congr _ _))
    (namedBorelZero_countable_union μ hDG A hA h₀)

theorem namedCompletedBorel_representative_mass_eq {G D : B} {X σ graph nulls P U V E F : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G)
    (hU : D ≤ U ∈ᴮ σ) (hV : D ≤ V ∈ᴮ σ) (hE : D ≤ E ∈ᴮ σ) (hF : D ≤ F ∈ᴮ σ)
    (h₀E : D ≤ μ.mass E =ᴮ checkedCut 0) (h₀F : D ≤ μ.mass F =ᴮ checkedCut 0)
    (hEq : D ≤ namedAgreesOff P U E) (hEq' : D ≤ namedAgreesOff P V F) :
    D ≤ μ.mass U =ᴮ μ.mass V :=
  (μ.finite.on hDG).eq_of_agreesOff hU hV (namedUnion₂_sigma (hDG.trans μ.finite.sigma) hE hF)
    (namedBorelZero_union₂ μ hDG hE hF h₀E h₀F) (namedAgreesOff_trans (namedAgreesOff_symm hEq) hEq')

/-- A coherent external reading of masses of actual completed event
names. Its defining comparison uses all possible Borel representatives. -/
structure NamedCompletionMass {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) where
  mass : bSet B → bSet B
  agrees : ∀ (D : B) (P Q N : bSet B), D ≤ G → D ≤ P ⊆ᴮ X → D ≤ Q ∈ᴮ σ → D ≤ N ∈ᴮ σ →
    D ≤ μ.mass N =ᴮ checkedCut 0 → D ≤ namedAgreesOff P Q N → D ≤ mass P =ᴮ μ.mass Q
  ext : ∀ P R : bSet B, G ⊓ (P =ᴮ R) ≤ mass P =ᴮ mass R

theorem exists_namedCompletionMass {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) : Nonempty (NamedCompletionMass μ) := by
  let R := namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)
  have hAt (P : bSet B) : ∃ Q N : bSet B,
      (G ⊓ (P ∈ᴮ R) ≤ Q ∈ᴮ σ) ∧ (G ⊓ (P ∈ᴮ R) ≤ N ∈ᴮ σ) ∧
      (G ⊓ (P ∈ᴮ R) ≤ μ.mass N =ᴮ checkedCut 0) ∧ (G ⊓ (P ∈ᴮ R) ≤ namedAgreesOff P Q N) :=
    exists_namedCompletedBorel_rep μ inf_le_left inf_le_right
  choose Q N hQ hN hz hEq using hAt
  let m (P : bSet B) := bSet.two_term_mixture (P ∈ᴮ R) (P ∈ᴮ R)ᶜ inf_compl_eq_bot
    (μ.mass (Q P)) (checkedCut 0)
  have hm (P : bSet B) : ((P ∈ᴮ R) ≤ m P =ᴮ μ.mass (Q P)) ∧
      ((P ∈ᴮ R)ᶜ ≤ m P =ᴮ checkedCut 0) :=
    bSet.mixing_lemma_two_term _ _ inf_compl_eq_bot _ _
  have hAgree (D : B) (P U E : bSet B) (hDG : D ≤ G) (hP : D ≤ P ⊆ᴮ X) (hU : D ≤ U ∈ᴮ σ)
      (hE : D ≤ E ∈ᴮ σ) (h₀ : D ≤ μ.mass E =ᴮ checkedCut 0) (hPE : D ≤ namedAgreesOff P U E) :
      D ≤ m P =ᴮ μ.mass U := by
    have hM : D ≤ P ∈ᴮ R := namedCompletedBorel_enter μ hDG hP hU hE h₀ hPE
    have hK := le_inf hDG hM
    exact bSet.bv_trans (hM.trans (hm P).1)
      (namedCompletedBorel_representative_mass_eq μ hDG (hK.trans (hQ P)) hU (hK.trans (hN P)) hE
        (hK.trans (hz P)) h₀ (hK.trans (hEq P)) hPE)
  refine ⟨⟨m,hAgree,?_⟩⟩
  intro P U
  let D := G ⊓ (P =ᴮ U)
  let a := P ∈ᴮ R
  have he : D = (D ⊓ a) ⊔ (D ⊓ aᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change D ≤ _
  rw [he]
  apply sup_le
  · let L := D ⊓ a
    have hLG : L ≤ G := inf_le_left.trans inf_le_left
    have hLP : L ≤ P ∈ᴮ R := inf_le_right
    have hEqPU : L ≤ P =ᴮ U := inf_le_left.trans inf_le_right
    have hLU : L ≤ U ∈ᴮ R := bSet.mem_congr hEqPU bSet.bv_refl hLP
    have hSub : L ≤ U ⊆ᴮ X := bSet.bv_powerset_spec.mpr
      (bSet.mem_of_mem_subset bSet.subset.mk_subset hLU)
    have hK := le_inf hLG hLP
    have hU := hAgree L U (Q P) (N P) hLG hSub (hK.trans (hQ P)) (hK.trans (hN P)) (hK.trans (hz P))
      (namedAgreesOff_eq_left (bSet.bv_symm hEqPU) (hK.trans (hEq P)))
    exact bSet.bv_trans (hLP.trans (hm P).1) (bSet.bv_symm hU)
  · let L := D ⊓ aᶜ
    have hEqPU : L ≤ P =ᴮ U := inf_le_left.trans inf_le_right
    have hLU : L ≤ (U ∈ᴮ R)ᶜ :=
      (le_inf hEqPU inf_le_right).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) P U)
    exact bSet.bv_trans (inf_le_right.trans (hm P).2) (bSet.bv_symm (hLU.trans (hm U).2))

namespace NamedCompletionMass
variable {G D : B} {X σ graph nulls : bSet B}
variable {μ : NamedProbabilityCutReading G X σ graph nulls}

theorem extends_borel (C : NamedCompletionMass μ) (hDG : D ≤ G) {P : bSet B} (hP : D ≤ P ∈ᴮ σ) :
    D ≤ C.mass P =ᴮ μ.mass P :=
  C.agrees D P P ∅ hDG (sigmaEvent_subset (hDG.trans μ.finite.sigma) hP) hP
    (hDG.trans μ.finite.empty_mem) (hDG.trans μ.finite.empty) (namedAgreesOff_of_eq bSet.bv_refl)

theorem rep_mass (C : NamedCompletionMass μ) (hDG : D ≤ G) {P Q N : bSet B}
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hQ : D ≤ Q ∈ᴮ σ) (hN : D ≤ N ∈ᴮ σ)
    (h₀ : D ≤ μ.mass N =ᴮ checkedCut 0) (hEq : D ≤ namedAgreesOff P Q N) :
    D ≤ C.mass P =ᴮ μ.mass Q :=
  C.agrees D P Q N hDG (bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset bSet.subset.mk_subset hP))
    hQ hN h₀ hEq

theorem bounds (C : NamedCompletionMass μ) (hDG : D ≤ G) {P : bSet B}
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) :
    (D ≤ C.mass P ∈ᴮ roundedCutCarrier B) ∧ (D ≤ checkedCut 0 ⊆ᴮ C.mass P) ∧
      (D ≤ C.mass P ⊆ᴮ checkedCut 1) := by
  obtain ⟨Q,N,hQ,hN,h0,hEq⟩ := exists_namedCompletedBorel_rep μ hDG hP
  have he := C.rep_mass hDG hP hQ hN h0 hEq
  have hK := le_inf hDG hQ
  exact ⟨bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hK.trans (μ.finite.typed _)),
    bSet.bv_rw'' (bSet.bv_symm he) (hK.trans (μ.finite.nonnegative _)) bSet.B_ext_subset_right,
    bSet.bv_rw'' (ϕ := fun A => A ⊆ᴮ checkedCut 1) (bSet.bv_symm he)
      (hK.trans (μ.finite.bounded _)) bSet.B_ext_subset_left⟩

end NamedCompletionMass

#print axioms namedCompletedBorel_representative_mass_eq
#print axioms exists_namedCompletionMass
end A4CH

