import A4CHNamedMeasureAtoms

/-! A sigma family in the Boolean model is closed under actual named
countable sections and relative differences. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem checkedSectionSequence {Γ : B} {N : bSet B} (F : ℕ → bSet B)
    (hF : ∀ k, Γ ≤ F k ∈ᴮ N) :
    ∃ f : bSet B, Γ ≤ bSet.is_func' bSet.omega N f ∧
      ∀ k : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat k) (F k) ∈ᴮ f := by
  let Ω : bSet B := bSet.omega
  let V (i : Ω.type) := F i.down
  have hc (i j : Ω.type) : (Ω.func i =ᴮ Ω.func j) ≤ V i =ᴮ V j := by
    by_cases h : i.down = j.down
    · change _ ≤ F i.down =ᴮ F j.down
      rw [h]
      exact bSet.bv_refl
    · have he : (Ω.func i =ᴮ Ω.func j) = ⊥ := bSet.of_nat_inj' h
      rw [he]
      exact bot_le
  let f := bSet.functionMk V hc
  have hEntry (k : ℕ) : (⊤ : B) ≤ bSet.pair (bSet.of_nat k) (F k) ∈ᴮ f :=
    bSet.functionMk_self (F := V) (h_congr := hc) (i := ULift.up k)
  refine ⟨f,le_inf (le_top.trans (bSet.functionMk_is_func V hc)) ?_,hEntry⟩
  let P (k : bSet B) : B := ⨆ A : bSet B, (A ∈ᴮ N) ⊓ (bSet.pair k A ∈ᴮ f)
  have hP : bSet.B_ext P :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
  change Γ ≤ ⨅ k : bSet B, (k ∈ᴮ Ω) ⟹ P k
  rw [omega_indexed_forall P hP]
  exact le_iInf fun k => le_iSup_of_le (F k) (le_inf (hF k) (le_top.trans (hEntry k)))

theorem namedIndexedUnion_sigma {Γ : B} {X S : bSet B} (F : ℕ → bSet B)
    (hS : Γ ≤ sigmaFamilyValue X S) (hF : ∀ k, Γ ≤ F k ∈ᴮ S) :
    Γ ≤ namedIndexedUnion F ∈ᴮ S := by
  obtain ⟨f,hf,hEntry⟩ := checkedSectionSequence F hF
  let U := namedIndexedUnion F
  have hU : Γ ≤ seqUnionValue S f U := by
    apply le_iInf
    intro z
    apply le_inf
    · rw [← deduction,namedIndexedUnion_mem,inf_iSup_eq']
      apply iSup_le
      intro k
      exact le_iSup_of_le (F k) (le_inf (le_inf (inf_le_left.trans (hF k)) inf_le_right)
        (le_iSup_of_le (bSet.of_nat k) (le_inf bSet.of_nat_mem_omega (le_top.trans (hEntry k)))))
    · rw [← deduction,namedIndexedUnion_mem]
      unfold seqUnionMemberValue
      rw [inf_iSup_eq']
      apply iSup_le
      intro A
      let Δ := Γ ⊓ (((A ∈ᴮ S) ⊓ (z ∈ᴮ A)) ⊓ ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i A ∈ᴮ f))
      have hInd : Δ ≤ ⨆ k : ℕ, bSet.pair (bSet.of_nat k) A ∈ᴮ f := by
        rw [← omega_indexed_exists (fun i => bSet.pair i A ∈ᴮ f) bSet.B_ext_pair_mem_left]
        exact inf_le_right.trans inf_le_right
      refine (le_inf le_rfl hInd).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro k
      apply le_iSup_of_le k
      have hEq := bSet.eq_of_is_func_of_eq (inf_le_left.trans (inf_le_left.trans (hf.trans inf_le_left)))
        bSet.bv_refl (show Δ ⊓ (bSet.pair (bSet.of_nat k) A ∈ᴮ f) ≤ bSet.pair (bSet.of_nat k) A ∈ᴮ f from inf_le_right)
        (le_top.trans (hEntry k))
      exact bSet.mem_congr bSet.bv_refl hEq (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  exact (le_inf (((hS.trans inf_le_right).trans (iInf_le _ f)).trans (iInf_le _ U))
    (le_inf hf hU)).trans bv_imp_elim

def namedRelationSection (X R i : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => bSet.pair i (X.func k) ∈ᴮ R)

theorem namedRelationSection_mem (X R i x : bSet B) :
    (x ∈ᴮ namedRelationSection X R i) = (x ∈ᴮ X) ⊓ (bSet.pair i x ∈ᴮ R) :=
  comprehension_mem_value X _ bSet.B_ext_pair_mem_right x

private theorem selectCountableSurjection {Γ : B} {U : bSet B}
    (hCount : Γ ≤ bSet.injects_into U bSet.omega) (hNE : Γ ≤ bSet.exists_mem U) :
    ∃ f : bSet B, Γ ≤ bSet.is_surj_onto bSet.omega U f := by
  have h := bSet.surjects_onto_of_injects_into' hCount hNE
  have he : bSet.B_ext (fun f => bSet.is_function bSet.omega U f ⊓ bSet.is_surj bSet.omega U f) :=
    bSet.B_ext_inf bSet.B_ext_is_function_right (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
  obtain ⟨f,hf⟩ := bSet.exists_convert (bSet.exists_surjection_of_surjects_onto h) he
  exact ⟨f,le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right)⟩

/-- Countable union of the actual sections of a relation. No external
enumerability of its internal index names is required. -/
theorem namedSectionUnion_sigma {Γ : B} {X S U R : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hCount : Γ ≤ bSet.injects_into U bSet.omega)
    (hSec : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ U) ⟹ (namedRelationSection X R i ∈ᴮ S)) :
    Γ ≤ namedBadUnion X U R ∈ᴮ S := by
  let e := bSet.exists_mem U
  have he : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [he]
  apply sup_le
  · let Δ := Γ ⊓ e
    obtain ⟨f,hf⟩ := selectCountableSurjection (inf_le_left.trans hCount) (show Δ ≤ bSet.exists_mem U from inf_le_right)
    have hAt (k : ℕ) : ∃ i : bSet B, Δ ≤ (i ∈ᴮ U) ⊓ (bSet.pair (bSet.of_nat k) i ∈ᴮ f) := by
      have h := ((hf.trans inf_le_left).trans inf_le_right).trans (iInf_le _ (bSet.of_nat k))
      exact bSet.exists_convert ((le_inf h bSet.of_nat_mem_omega).trans bv_imp_elim)
        (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    choose I hI using hAt
    let F (k : ℕ) := namedRelationSection X R (I k)
    have hF (k : ℕ) : Δ ≤ F k ∈ᴮ S :=
      (le_inf (inf_le_left.trans (hSec.trans (iInf_le _ (I k)))) ((hI k).trans inf_le_left)).trans bv_imp_elim
    have hEq : Δ ≤ namedBadUnion X U R =ᴮ namedIndexedUnion F := by
      apply bSet.subset_ext
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro z
        rw [← deduction,namedBadUnion_mem,namedIndexedUnion_mem,inf_iSup_eq',inf_iSup_eq']
        apply iSup_le
        intro i
        let Ξ := Δ ⊓ ((z ∈ᴮ X) ⊓ ((i ∈ᴮ U) ⊓ (bSet.pair i z ∈ᴮ R)))
        have hLook : Ξ ≤ ⨆ k : ℕ, bSet.pair (bSet.of_nat k) i ∈ᴮ f := by
          rw [← omega_indexed_exists (fun k => bSet.pair k i ∈ᴮ f) bSet.B_ext_pair_mem_left]
          exact (le_inf (inf_le_left.trans ((hf.trans inf_le_right).trans (iInf_le _ i)))
            (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim
        refine (le_inf le_rfl hLook).trans ?_
        rw [inf_iSup_eq']
        apply iSup_le
        intro k
        apply le_iSup_of_le k
        change _ ≤ z ∈ᴮ namedRelationSection X R (I k)
        rw [namedRelationSection_mem]
        let Θ := Ξ ⊓ (bSet.pair (bSet.of_nat k) i ∈ᴮ f)
        have hΔ : Θ ≤ Δ := inf_le_left.trans inf_le_left
        have eq := bSet.eq_of_is_func_of_eq (hΔ.trans (hf.trans (inf_le_left.trans inf_le_left)))
          bSet.bv_refl (show Θ ≤ bSet.pair (bSet.of_nat k) i ∈ᴮ f from inf_le_right) (hΔ.trans ((hI k).trans inf_le_right))
        exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          ((le_inf eq (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
            (bSet.B_ext_pair_mem_left i (I k)))
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro z
        rw [← deduction,namedBadUnion_mem,namedIndexedUnion_mem,inf_iSup_eq']
        apply iSup_le
        intro k
        change Δ ⊓ (z ∈ᴮ namedRelationSection X R (I k)) ≤ _
        rw [namedRelationSection_mem]
        exact le_inf (inf_le_right.trans inf_le_left) (le_iSup_of_le (I k)
          (le_inf (inf_le_left.trans ((hI k).trans inf_le_left)) (inf_le_right.trans inf_le_right)))
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedIndexedUnion_sigma F (inf_le_left.trans hS) hF)
  · let Δ := Γ ⊓ eᶜ
    have hSub : Δ ≤ namedBadUnion X U R ⊆ᴮ (∅ : bSet B) := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,namedBadUnion_mem]
      have hE : Δ ⊓ ((z ∈ᴮ X) ⊓ ⨆ i : bSet B, (i ∈ᴮ U) ⊓ (bSet.pair i z ∈ᴮ R)) ≤ e :=
        inf_le_right.trans (inf_le_right.trans (iSup_le fun i => le_iSup_of_le i inf_le_left))
      exact ((le_inf hE (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    have hEq : Δ ≤ (∅ : bSet B) =ᴮ namedBadUnion X U R := bSet.subset_ext bSet.empty_subset hSub
    exact bSet.mem_congr hEq bSet.bv_refl
      (inf_le_left.trans (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))

def namedRelativeComplement (X A : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k => (X.func k ∈ᴮ A)ᶜ)

theorem namedRelativeComplement_mem (X A z : bSet B) :
    (z ∈ᴮ namedRelativeComplement X A) = (z ∈ᴮ X) ⊓ (z ∈ᴮ A)ᶜ :=
  comprehension_mem_value X _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left)) z

theorem namedRelativeComplement_sigma {Γ : B} {X S A : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hA : Γ ≤ A ∈ᴮ S) :
    Γ ≤ namedRelativeComplement X A ∈ᴮ S := by
  let C := namedRelativeComplement X A
  have hC : Γ ≤ relativeComplementValue X A C := by
    refine le_inf bSet.subset.mk_subset (le_iInf fun z => ?_)
    rw [← deduction,namedRelativeComplement_mem]
    apply le_inf
    · rw [← deduction]
      exact inf_le_right.trans inf_le_right
    · rw [← deduction]
      exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  exact (le_inf (((hS.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ A)).trans (iInf_le _ C))
    (le_inf hA hC)).trans bv_imp_elim

theorem namedUnion₂_sigma {Γ : B} {X S A C : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hA : Γ ≤ A ∈ᴮ S) (hC : Γ ≤ C ∈ᴮ S) :
    Γ ≤ namedUnion₂ A C ∈ᴮ S := by
  let F (n : ℕ) := if n = 0 then A else C
  have h (n : ℕ) : Γ ≤ F n ∈ᴮ S := by
    by_cases hn : n = 0 <;> simp [F,hn,hA,hC]
  have hMem (z : bSet B) : (z ∈ᴮ namedIndexedUnion F) = (z ∈ᴮ namedUnion₂ A C) := by
    rw [namedIndexedUnion_mem,namedUnion₂_mem]
    apply le_antisymm
    · exact iSup_le fun n => by by_cases hn : n = 0 <;> simp [F,hn]
    · exact sup_le (le_iSup_of_le 0 (by simp [F])) (le_iSup_of_le 1 (by simp [F]))
  have he : Γ ≤ namedIndexedUnion F =ᴮ namedUnion₂ A C := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf fun z => by rw [hMem,ba_imp_self]; exact le_top
    · rw [bSet.subset_unfold']
      exact le_iInf fun z => by rw [hMem,ba_imp_self]; exact le_top
  exact bSet.mem_congr he bSet.bv_refl (namedIndexedUnion_sigma F hS h)

#print axioms namedSectionUnion_sigma
#print axioms namedRelativeComplement_sigma

end A4CH
