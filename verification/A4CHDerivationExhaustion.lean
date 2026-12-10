import A4CHDerivationGraftResult
import A4CHDerivationExtensional
import A4CHBorelLeafCodes

/-! For an internal sequence of generators, the real-coded events form an
actual sigma algebra and contain the generated Borel algebra. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def emptyDerivationCode : bSet B := weightedNatName (fun j => if j = 0 then ⊤ else ⊥)

private theorem emptyDerivation_bit (tag i j : ℕ) :
    codedDerivationBit (emptyDerivationCode : bSet B) tag i j =
      if tag = 0 ∧ i = 0 ∧ j = 0 then ⊤ else ⊥ := by
  unfold codedDerivationBit emptyDerivationCode
  rw [weightedNatName_mem]
  have h : Nat.pair tag (Nat.pair i j) = 0 ↔ tag = 0 ∧ i = 0 ∧ j = 0 := by
    change Nat.pair tag (Nat.pair i j) = Nat.pair 0 (Nat.pair 0 0) ↔ _
    simp only [Nat.pair_eq_pair]
  simp only [h]

private theorem empty_name_mem (z : bSet B) : (z ∈ᴮ (∅ : bSet B)) = ⊥ :=
  le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le

private theorem emptyDerivation_value (X generators : bSet B) :
    (⊤ : B) ≤ codedDerivationValue X generators emptyDerivationCode ∅ := by
  refine le_inf ?_ (le_iSup_of_le (∅ : bSet B) (le_inf ?_ ?_))
  · refine le_inf (le_inf (bSet.bv_powerset_spec.mp (weightedNatName_subset_omega _)) ?_) ?_
    · rw [codedWellFounded_indexed]
      unfold indexedWellFoundedDependency
      apply le_iInf
      intro S
      rw [← deduction,← deduction]
      simp [emptyDerivation_bit,imp_top_iff_le.mpr le_top]
    · rw [codedDerivationUnary_mem]
      simp [emptyDerivation_bit]
  · rw [codedDerivationEvaluation_indexed]
    apply le_iInf
    intro i
    rw [← deduction]
    apply le_iInf
    intro x
    rw [← deduction]
    simp [indexedDerivationNodeValue,emptyDerivation_bit,derivationBit,empty_name_mem,biimp]
  · apply bSet.subset_ext bSet.empty_subset
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedDerivationResult_mem]
    simp [derivationBit,empty_name_mem]

private def codedBorelFamily (X generators : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.bv_powerset X) (fun i =>
    ⨆ C : bSet B, codedDerivationValue X generators C ((bSet.bv_powerset X).func i))

private theorem codedBorelFamily_mem (X generators A : bSet B) :
    (A ∈ᴮ codedBorelFamily X generators) =
      (A ∈ᴮ bSet.bv_powerset X) ⊓ ⨆ C : bSet B, codedDerivationValue X generators C A := by
  unfold codedBorelFamily
  exact comprehension_mem_value _ _ (bSet.B_ext_iSup (h := fun C => codedDerivationValue_result_ext X generators C)) _

private theorem codedBorelFamily_complement {Γ : B} {X generators A C : bSet B}
    (hA : Γ ≤ A ∈ᴮ codedBorelFamily X generators) (hC : Γ ≤ relativeComplementValue X A C) :
    Γ ≤ C ∈ᴮ codedBorelFamily X generators := by
  rw [codedBorelFamily_mem] at hA ⊢
  obtain ⟨code,F,hShape,hF,hAeq⟩ := exists_codedDerivation_witness (hA.trans inf_le_right)
  let R := namedDerivationResult X F (bSet.of_nat 0)
  have hc (z : bSet B) : Γ ⊓ (z ∈ᴮ X) ≤ biimp (z ∈ᴮ C) ((z ∈ᴮ A)ᶜ) :=
    (le_inf (inf_le_left.trans ((hC.trans inf_le_right).trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim
  have he (z : bSet B) : bSet.B_ext (fun Y => biimp (z ∈ᴮ C) ((z ∈ᴮ Y)ᶜ)) := by
    unfold biimp
    exact bSet.B_ext_inf
      (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const))
  have hCR : Γ ≤ relativeComplementValue X R C := by
    refine le_inf (hC.trans inf_le_left) (le_iInf fun z => ?_)
    rw [← deduction]
    exact (le_inf (inf_le_left.trans hAeq) (hc z)).trans (he z A R)
  refine le_inf (bSet.bv_powerset_spec.mp (hC.trans inf_le_left)) (le_iSup_of_le (graftedDerivationCode (fun _ => code) true) ?_)
  exact graftedDerivation_complement X generators code F C hShape hF hCR

theorem namedSeqUnion_lookup {Γ : B} {N f U : bSet B} (A : ℕ → bSet B)
    (hA : ∀ n, Γ ≤ (A n ∈ᴮ N) ⊓ (bSet.pair (bSet.of_nat n) (A n) ∈ᴮ f))
    (hF : Γ ≤ bSet.is_func' bSet.omega N f) (hU : Γ ≤ seqUnionValue N f U) :
    Γ ≤ U =ᴮ namedIndexedUnion A := by
  have hSeq (z : bSet B) : Γ ≤ biimp (z ∈ᴮ U) (A4CodedNull.seqUnionMemberValue f N z) := hU.trans (iInf_le _ z)
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedIndexedUnion_mem]
    let Δ := Γ ⊓ (z ∈ᴮ U)
    have hz : Δ ≤ A4CodedNull.seqUnionMemberValue f N z :=
      (le_inf (inf_le_left.trans ((hSeq z).trans biimp_mp)) inf_le_right).trans bv_imp_elim
    refine (le_inf le_rfl hz).trans ?_
    unfold A4CodedNull.seqUnionMemberValue
    rw [inf_iSup_eq']
    apply iSup_le
    intro T
    let Ξ := Δ ⊓ (((T ∈ᴮ N) ⊓ (z ∈ᴮ T)) ⊓ ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i T ∈ᴮ f))
    have hi : Ξ ≤ ⨆ n : ℕ, bSet.pair (bSet.of_nat n) T ∈ᴮ f := by
      rw [← omega_indexed_exists (fun i => bSet.pair i T ∈ᴮ f) bSet.B_ext_pair_mem_left]
      exact inf_le_right.trans inf_le_right
    refine (le_inf le_rfl hi).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    apply le_iSup_of_le n
    let Ω := Ξ ⊓ (bSet.pair (bSet.of_nat n) T ∈ᴮ f)
    have hΓ : Ω ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hSame : Ω ≤ T =ᴮ A n := bSet.eq_of_is_func_of_eq (hΓ.trans (hF.trans inf_le_left)) bSet.bv_refl
      inf_le_right (hΓ.trans ((hA n).trans inf_le_right))
    exact bSet.mem_congr bSet.bv_refl hSame
      (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro n
    let Δ := Γ ⊓ (z ∈ᴮ A n)
    have hIn : Δ ≤ A4CodedNull.seqUnionMemberValue f N z := le_iSup_of_le (A n) (le_inf
      (le_inf (inf_le_left.trans ((hA n).trans inf_le_left)) inf_le_right)
      (le_iSup_of_le (bSet.of_nat n) (le_inf bSet.of_nat_mem_omega (inf_le_left.trans ((hA n).trans inf_le_right)))))
    exact (le_inf (inf_le_left.trans ((hSeq z).trans biimp_mpr)) hIn).trans bv_imp_elim

private theorem namedIndexedUnion_congr {Γ : B} {A R : ℕ → bSet B}
    (he : ∀ n, Γ ≤ A n =ᴮ R n) : Γ ≤ namedIndexedUnion A =ᴮ namedIndexedUnion R := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedIndexedUnion_mem,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro n
    exact le_iSup_of_le n (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (he n)) inf_le_right)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedIndexedUnion_mem,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro n
    exact le_iSup_of_le n (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (bSet.bv_symm (he n))) inf_le_right)

private theorem codedBorelFamily_countable_union {Γ : B} {X generators f U : bSet B}
    (hF : Γ ≤ bSet.is_func' bSet.omega (codedBorelFamily X generators) f)
    (hU : Γ ≤ seqUnionValue (codedBorelFamily X generators) f U) : Γ ≤ U ∈ᴮ codedBorelFamily X generators := by
  let N := codedBorelFamily X generators
  have hAt (n : ℕ) : ∃ A : bSet B, Γ ≤ (A ∈ᴮ N) ⊓ (bSet.pair (bSet.of_nat n) A ∈ᴮ f) := by
    have hf := (hF.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n))
    exact bSet.exists_convert ((le_inf hf bSet.of_nat_mem_omega).trans bv_imp_elim)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose A hA using hAt
  have hs (n : ℕ) : Γ ≤ (A n ∈ᴮ bSet.bv_powerset X) ⊓
      ⨆ C : bSet B, codedDerivationValue X generators C (A n) :=
    ((hA n).trans inf_le_left).trans_eq (codedBorelFamily_mem _ _ _)
  choose C V hS hV he using fun n => exists_codedDerivation_witness ((hs n).trans inf_le_right)
  let R (n : ℕ) := namedDerivationResult X (V n) (bSet.of_nat 0)
  have hName : Γ ≤ U =ᴮ namedIndexedUnion R :=
    bSet.bv_trans (namedSeqUnion_lookup A hA hF hU) (namedIndexedUnion_congr he)
  have hValue := graftedDerivation_union X generators C V hS hV
  rw [codedBorelFamily_mem]
  refine le_inf (bSet.bv_powerset_spec.mp ?_) (le_iSup_of_le (graftedDerivationCode C false) ?_)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    have hz : Γ ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ namedIndexedUnion A :=
      bSet.mem_congr bSet.bv_refl (inf_le_left.trans (namedSeqUnion_lookup A hA hF hU)) inf_le_right
    rw [namedIndexedUnion_mem] at hz
    refine (le_inf le_rfl hz).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    exact bSet.mem_of_mem_subset
      (inf_le_left.trans (inf_le_left.trans (bSet.bv_powerset_spec.mpr ((hs n).trans inf_le_left)))) inf_le_right
  · exact (le_inf (bSet.bv_symm hName) hValue).trans
      (codedDerivationValue_result_ext X generators _ (namedIndexedUnion R) U)

private theorem codedBorelFamily_sigma (X generators : bSet B) :
    (⊤ : B) ≤ sigmaFamilyValue X (codedBorelFamily X generators) := by
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro A
    rw [← deduction,codedBorelFamily_mem]
    exact inf_le_right.trans inf_le_left
  · rw [codedBorelFamily_mem]
    exact le_inf (bSet.bv_powerset_spec.mp bSet.empty_subset) (le_iSup_of_le _ (emptyDerivation_value X generators))
  · apply le_iInf
    intro A
    apply le_iInf
    intro C
    rw [← deduction,top_inf_eq]
    exact codedBorelFamily_complement inf_le_left inf_le_right
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction,top_inf_eq]
    exact codedBorelFamily_countable_union inf_le_left inf_le_right

/-- Every set in the internally generated sigma algebra of any actual
countable named generator family has a real derivation code. -/
theorem generatedBorel_hasDerivationCode {Γ : B} {X G generators A : bSet B}
    (hFunc : Γ ≤ bSet.is_func generators)
    (hG : Γ ≤ G ⊆ᴮ bSet.bv_powerset X)
    (hIndex : Γ ≤ ⨅ S : bSet B, (S ∈ᴮ G) ⟹
      ⨆ i : bSet B, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i S ∈ᴮ generators))
    (hA : Γ ≤ A ∈ᴮ generatedBorelName X G) :
    Γ ≤ ⨆ C : bSet B, codedDerivationValue X generators C A := by
  have hSub : Γ ≤ G ⊆ᴮ codedBorelFamily X generators := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro S
    rw [← deduction,codedBorelFamily_mem]
    have hs : Γ ⊓ (S ∈ᴮ G) ≤ S ∈ᴮ bSet.bv_powerset X :=
      bSet.mem_of_mem_subset (inf_le_left.trans hG) inf_le_right
    exact le_inf hs (namedGenerator_hasLeafCode (inf_le_left.trans hFunc) (bSet.bv_powerset_spec.mpr hs)
      ((le_inf (inf_le_left.trans (hIndex.trans (iInf_le _ S))) inf_le_right).trans bv_imp_elim))
  have hc := bSet.mem_of_mem_subset (generatedBorelName_minimal hSub (le_top.trans (codedBorelFamily_sigma X generators))) hA
  exact (hc.trans_eq (codedBorelFamily_mem _ _ _)).trans inf_le_right

#print axioms generatedBorel_hasDerivationCode

end A4CH

