import A4CHNamedBorelNullIdeal
import A4CHDerivationExhaustion

/-! The completion of an actual named Borel sigma algebra is itself an
actual named sigma algebra. Its elements admit Borel representatives
with measurable zero exceptions. -/

open Lattice A4Borel A4CodedNull A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedAgreesOff_at {D : B} {P Q N x : bSet B}
    (h : D ≤ namedAgreesOff P Q N) (hx : D ≤ (x ∈ᴮ N)ᶜ) :
    D ≤ biimp (x ∈ᴮ P) (x ∈ᴮ Q) :=
  (le_inf (h.trans (iInf_le _ x)) hx).trans bv_imp_elim

theorem namedAgreesOff_of_eq {D : B} {P Q N : bSet B} (he : D ≤ P =ᴮ Q) :
    D ≤ namedAgreesOff P Q N := by
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_inf
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans he)) inf_le_right
  · rw [← deduction]
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans he))) inf_le_right

theorem namedAgreesOff_symm {D : B} {P Q N : bSet B} (h : D ≤ namedAgreesOff P Q N) :
    D ≤ namedAgreesOff Q P N := by
  apply le_iInf
  intro x
  rw [← deduction]
  have he := namedAgreesOff_at (inf_le_left.trans h) (inf_le_right : D ⊓ (x ∈ᴮ N)ᶜ ≤ (x ∈ᴮ N)ᶜ)
  exact le_inf (he.trans biimp_mpr) (he.trans biimp_mp)

theorem namedAgreesOff_enlarge {D : B} {P Q E N : bSet B}
    (h : D ≤ namedAgreesOff P Q E) (he : D ≤ E ⊆ᴮ N) :
    D ≤ namedAgreesOff P Q N := by
  apply le_iInf
  intro x
  rw [← deduction]
  apply namedAgreesOff_at (inf_le_left.trans h)
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have hN := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans he))
    (inf_le_right : (D ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ E) ≤ x ∈ᴮ E)
  exact (le_inf hN (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le

theorem namedAgreesOff_eq_left {D : B} {P R Q N : bSet B}
    (he : D ≤ P =ᴮ R) (h : D ≤ namedAgreesOff R Q N) :
    D ≤ namedAgreesOff P Q N := by
  apply le_iInf
  intro x
  rw [← deduction]
  have hh := namedAgreesOff_at (inf_le_left.trans h) (inf_le_right : D ⊓ (x ∈ᴮ N)ᶜ ≤ (x ∈ᴮ N)ᶜ)
  apply le_inf
  · rw [← deduction]
    have hR := bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans he))
      (inf_le_right : (D ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ P) ≤ x ∈ᴮ P)
    exact (le_inf (inf_le_left.trans (hh.trans biimp_mp)) hR).trans bv_imp_elim
  · rw [← deduction]
    have hR := (le_inf (inf_le_left.trans (hh.trans biimp_mpr))
      (inf_le_right : (D ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ Q) ≤ x ∈ᴮ Q)).trans bv_imp_elim
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans he))) hR

theorem namedAgreesOff_indexedUnion {D : B} {I : Type} {A C : I → bSet B} {N : bSet B}
    (h : ∀ i, D ≤ namedAgreesOff (A i) (C i) N) :
    D ≤ namedAgreesOff (namedIndexedUnion A) (namedIndexedUnion C) N := by
  apply le_iInf
  intro x
  rw [← deduction,namedIndexedUnion_mem,namedIndexedUnion_mem]
  let K := D ⊓ (x ∈ᴮ N)ᶜ
  have hh (i : I) : K ≤ biimp (x ∈ᴮ A i) (x ∈ᴮ C i) :=
    namedAgreesOff_at (inf_le_left.trans (h i)) inf_le_right
  apply le_inf
  · rw [← deduction,inf_iSup_eq']
    exact iSup_le fun i => le_iSup_of_le i
      ((le_inf (inf_le_left.trans ((hh i).trans biimp_mp)) inf_le_right).trans bv_imp_elim)
  · rw [← deduction,inf_iSup_eq']
    exact iSup_le fun i => le_iSup_of_le i
      ((le_inf (inf_le_left.trans ((hh i).trans biimp_mpr)) inf_le_right).trans bv_imp_elim)

private theorem completedBorelRep_second_ext (P E : bSet B) :
    bSet.B_ext (fun Q => namedAgreesOff P Q E) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))))

private theorem completedBorelRep_exception_ext (P Q : bSet B) :
    bSet.B_ext (namedAgreesOff P Q) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
    (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const))

/-- A completed event has a genuine Borel representative and a
measurable Borel zero exception in the original law. -/
theorem exists_namedCompletedBorel_rep {G D : B} {X σ graph nulls P : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G)
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) :
    ∃ Q N : bSet B, (D ≤ Q ∈ᴮ σ) ∧ (D ≤ N ∈ᴮ σ) ∧
      (D ≤ μ.mass N =ᴮ checkedCut 0) ∧ (D ≤ namedAgreesOff P Q N) := by
  rw [namedCompletedFamily_mem] at hP
  obtain ⟨Q,hQ⟩ := bSet.exists_convert (hP.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun E =>
      bSet.B_ext_inf bSet.B_ext_const (completedBorelRep_second_ext P E))))
  obtain ⟨E,hE⟩ := bSet.exists_convert (hQ.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (completedBorelRep_exception_ext P Q))
  obtain ⟨N,hN,h0,hEN⟩ := exists_namedBorelOuterNull_cover μ hDG (hE.trans inf_le_left)
  exact ⟨Q,N,hQ.trans inf_le_left,hN,h0,namedAgreesOff_enlarge (hE.trans inf_le_right) hEN⟩

theorem namedCompletedBorel_enter {G D : B} {X σ graph nulls P Q N : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G)
    (hP : D ≤ P ⊆ᴮ X) (hQ : D ≤ Q ∈ᴮ σ) (hN : D ≤ N ∈ᴮ σ)
    (h0 : D ≤ μ.mass N =ᴮ checkedCut 0) (hEq : D ≤ namedAgreesOff P Q N) :
    D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) := by
  rw [namedCompletedFamily_mem]
  exact le_inf (bSet.bv_powerset_spec.mp hP) (le_iSup_of_le Q (le_inf hQ (le_iSup_of_le N
    (le_inf (namedBorelOuterNull_enter μ hDG hN h0 bSet.subset_self) hEq))))

private theorem namedAgreesOff_complement_value {D : B} {X P Q V N : bSet B}
    (hV : D ≤ relativeComplementValue X P V) (hEq : D ≤ namedAgreesOff P Q N) :
    D ≤ namedAgreesOff V (namedRelativeComplement X Q) N := by
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeComplement_mem]
  let K := D ⊓ (x ∈ᴮ N)ᶜ
  have hPQ : K ≤ biimp (x ∈ᴮ P) (x ∈ᴮ Q) := namedAgreesOff_at (inf_le_left.trans hEq) inf_le_right
  have hQNot (E : B) (hEK : E ≤ K) (hp : E ≤ (x ∈ᴮ P)ᶜ) : E ≤ (x ∈ᴮ Q)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have hp' := (le_inf (inf_le_left.trans (hEK.trans (hPQ.trans biimp_mpr))) inf_le_right).trans bv_imp_elim
    exact (le_inf hp' (inf_le_left.trans hp)).trans inf_compl_eq_bot.le
  have hPNot (E : B) (hEK : E ≤ K) (hq : E ≤ (x ∈ᴮ Q)ᶜ) : E ≤ (x ∈ᴮ P)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have hq' := (le_inf (inf_le_left.trans (hEK.trans (hPQ.trans biimp_mp))) inf_le_right).trans bv_imp_elim
    exact (le_inf hq' (inf_le_left.trans hq)).trans inf_compl_eq_bot.le
  have hImp (E : B) (hEK : E ≤ K) (hx : E ≤ x ∈ᴮ X) :
      E ≤ biimp (x ∈ᴮ V) (x ∈ᴮ P)ᶜ :=
    (le_inf (hEK.trans (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ x))))) hx).trans bv_imp_elim
  apply le_inf
  · rw [← deduction]
    let E := K ⊓ (x ∈ᴮ V)
    have hX : E ≤ x ∈ᴮ X := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (hV.trans inf_le_left))) inf_le_right
    exact le_inf hX (hQNot E inf_le_left
      ((le_inf ((hImp E inf_le_left hX).trans biimp_mp) inf_le_right).trans bv_imp_elim))
  · rw [← deduction]
    let E := K ⊓ ((x ∈ᴮ X) ⊓ (x ∈ᴮ Q)ᶜ)
    have hX : E ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
    exact (le_inf ((hImp E inf_le_left hX).trans biimp_mpr)
      (hPNot E inf_le_left (inf_le_right.trans inf_le_right))).trans bv_imp_elim

/-- The actual completion by the full outer null ideal is a genuine
model sigma algebra. -/
theorem namedCompletedBorel_sigma {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) :
    G ≤ sigmaFamilyValue X (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) := by
  let R := namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · exact namedCompletedFamily_contains μ.finite.sigma μ.finite.empty_mem (namedBorelOuterNull_empty μ)
  · apply le_iInf
    intro P
    apply le_iInf
    intro V
    rw [← deduction]
    let D := G ⊓ ((P ∈ᴮ R) ⊓ relativeComplementValue X P V)
    have hDG : D ≤ G := inf_le_left
    have hV : D ≤ relativeComplementValue X P V := inf_le_right.trans inf_le_right
    obtain ⟨Q,N,hQ,hN,h0,hEq⟩ := exists_namedCompletedBorel_rep μ hDG (inf_le_right.trans inf_le_left : D ≤ P ∈ᴮ R)
    exact namedCompletedBorel_enter μ hDG (hV.trans inf_le_left)
      (namedRelativeComplement_sigma (hDG.trans μ.finite.sigma) hQ) hN h0
      (namedAgreesOff_complement_value hV hEq)
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction]
    let D := G ⊓ (bSet.is_func' bSet.omega R f ⊓ seqUnionValue R f U)
    have hDG : D ≤ G := inf_le_left
    have hF : D ≤ bSet.is_func' bSet.omega R f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue R f U := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hAt (n : ℕ) : ∃ Q N : bSet B, (D ≤ Q ∈ᴮ σ) ∧ (D ≤ N ∈ᴮ σ) ∧
        (D ≤ μ.mass N =ᴮ checkedCut 0) ∧ (D ≤ namedAgreesOff (E n) Q N) :=
      exists_namedCompletedBorel_rep μ hDG ((hE n).trans inf_le_left)
    choose Q N hQ hN h0 hEq using hAt
    have he := namedSeqUnion_lookup E hE hF hU
    have hS : D ≤ U ⊆ᴮ X := by
      apply namedEvent_subset_of_mem
      intro z
      have hZ := bSet.mem_congr bSet.bv_refl (inf_le_left.trans he)
        (inf_le_right : D ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
      rw [namedIndexedUnion_mem] at hZ
      refine (le_inf inf_le_left hZ).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro n
      have hEn : D ≤ E n ⊆ᴮ X :=
        bSet.bv_powerset_spec.mpr (((hE n).trans inf_le_left).trans_eq
          (namedCompletedFamily_mem X σ (namedBorelOuterNull X σ μ.mass) (E n)) |>.trans inf_le_left)
      exact bSet.mem_of_mem_subset (inf_le_left.trans hEn) inf_le_right
    have hn (n : ℕ) : D ≤ N n ⊆ᴮ namedIndexedUnion N := by
      apply namedEvent_subset_of_mem
      intro z
      rw [namedIndexedUnion_mem]
      exact inf_le_right.trans (le_iSup (fun j => z ∈ᴮ N j) n)
    exact namedCompletedBorel_enter μ hDG hS (namedIndexedUnion_sigma Q (hDG.trans μ.finite.sigma) hQ)
      (namedIndexedUnion_sigma N (hDG.trans μ.finite.sigma) hN)
      (namedBorelZero_countable_union μ hDG N hN h0)
      (namedAgreesOff_eq_left he (namedAgreesOff_indexedUnion (fun n => namedAgreesOff_enlarge (hEq n) (hn n))))

#print axioms exists_namedCompletedBorel_rep
#print axioms namedCompletedBorel_sigma
end A4CH

