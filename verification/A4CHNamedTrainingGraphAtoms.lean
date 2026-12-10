import A4CHNamedTrainingGraphSingleton
import A4CHNamedIidCutPositive

/-! The atom/diffuse clauses of the named learning experiment follow
from the actual completed iid law on finite graph-layout records. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- In the point-atom family, a non-atom point has a null singleton. -/
theorem namedInputDiffuse_singleton_null (G : B) (X N : bSet B) :
    G ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ namedTrainingPointAtoms X N)ᶜ) ⟹
      (({x} : bSet B) ∈ᴮ N) := by
  apply le_iInf
  intro x
  rw [← deduction,namedTrainingPointAtoms_mem,← compl_compl (({x} : bSet B) ∈ᴮ N),
    le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  simp only [compl_compl]
  let D := (G ⊓ ((x ∈ᴮ X) ⊓ ((x ∈ᴮ X) ⊓ (({x} : bSet B) ∈ᴮ N)ᶜ)ᶜ)) ⊓ (({x} : bSet B) ∈ᴮ N)ᶜ
  have hAt : D ≤ (x ∈ᴮ X) ⊓ (({x} : bSet B) ∈ᴮ N)ᶜ :=
    le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right
  exact (le_inf hAt (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

theorem namedTrainingGraph_singletonBorel {G : B} {n : ℕ} {X σ graph nulls jg jn : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ)) :
    G ≤ ⨅ s : bSet B, (s ∈ᴮ namedIidTrainingTuple X n) ⟹ (({s} : bSet B) ∈ᴮ namedTrainingGraphBorel n X σ) := by
  apply le_iInf
  intro s
  rw [← deduction]
  obtain ⟨_,_,_,hM,_⟩ := namedTrainingGraphSingleton_mass μ ν hCyl hIn
    (inf_le_left : G ⊓ (s ∈ᴮ namedIidTrainingTuple X n) ≤ G) inf_le_right
  exact hM

set_option maxHeartbeats 1200000 in
/-- Every non-atomic training graph has a nonatomic input coordinate.
The action of the genuine iid law on a singleton is the product of the
single-input singleton masses, including the zero-coordinate sample. -/
theorem namedTrainingGraph_diffuse_live {G : B} {n : ℕ} {X σ graph nulls jg jn : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ))
    (s : bSet B) :
    let S := namedIidTrainingTuple X n
    let A := namedTrainingPointAtoms X (namedBorelOuterNull X σ μ.mass)
    let T := namedTrainingPointAtoms S (namedBorelOuterNull S (namedTrainingGraphBorel n X σ)
      (namedTrainingGraphReading ν).mass)
    (G ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ T)ᶜ ≤ diffuseTrainingValue X A s n := by
  let S := namedIidTrainingTuple X n
  let W := namedTrainingGraphBorel n X σ
  let P := namedTrainingGraphReading ν
  let N := namedBorelOuterNull X σ μ.mass
  let M := namedBorelOuterNull S W P.mass
  let A := namedTrainingPointAtoms X N
  let T := namedTrainingPointAtoms S M
  let Q := (G ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ T)ᶜ
  let L := diffuseTrainingValue X A s n
  change Q ≤ L
  rw [← compl_compl L,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  let D := Q ⊓ Lᶜ
  have hDG : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hs : D ≤ s ∈ᴮ S := inf_le_left.trans (inf_le_left.trans inf_le_right)
  obtain ⟨v,hv,hsv,hM,hP⟩ := namedTrainingGraphSingleton_mass μ ν hCyl hIn hDG hs
  have hAtom (i : Fin n) : D ≤ v i ∈ᴮ A := by
    rw [← compl_compl (v i ∈ᴮ A),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have hp : D ≤ bSet.pair (bSet.of_nat i.val) (v i) ∈ᴮ s := by
      apply bSet.mem_congr bSet.bv_refl (bSet.bv_symm hsv)
      rw [namedTrainingArrayGraph_mem_pair]
      exact bSet.bv_refl
    have hL : D ⊓ (v i ∈ᴮ A)ᶜ ≤ L := by
      unfold L diffuseTrainingValue diffuseCoordinateValue
      apply le_iSup_of_le i
      apply le_iSup_of_le (v i)
      exact le_inf (le_inf (inf_le_left.trans (hv i)) inf_le_right) (inf_le_left.trans hp)
    exact (le_inf hL (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
  let E (i : Fin n) : bSet B := {v i}
  let C (i : Fin n) : bSet B := μ.mass (E i)
  have hE (i : Fin n) : D ≤ E i ∈ᴮ σ :=
    (le_inf (hDG.trans (hIn.trans (iInf_le _ (v i)))) (hv i)).trans bv_imp_elim
  have hTyped (i : Fin n) : D ≤ C i ∈ᴮ roundedCutCarrier B :=
    (le_inf hDG (hE i)).trans (μ.finite.typed _)
  have hUpper (i : Fin n) : D ≤ C i ⊆ᴮ checkedCut 1 :=
    (le_inf hDG (hE i)).trans (μ.finite.bounded _)
  have hPos (i : Fin n) : D ≤ rationalTag 0 ∈ᴮ C i := by
    have hNeg : D ≤ (E i ∈ᴮ N)ᶜ :=
      ((hAtom i).trans_eq (namedTrainingPointAtoms_mem X N (v i))).trans inf_le_right
    have hNonzero : D ≤ (C i =ᴮ checkedCut 0)ᶜ := by
      rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      have hNull : D ⊓ (C i =ᴮ checkedCut 0) ≤ E i ∈ᴮ N :=
        (namedBorelOuterNull_borel_eq_zero_iff μ (inf_le_left.trans hDG) (inf_le_left.trans (hE i))).mpr inf_le_right
      exact (le_inf hNull (inf_le_left.trans hNeg)).trans inf_compl_eq_bot.le
    have hZero : D ≤ checkedCut 0 ⊆ᴮ C i := (le_inf hDG (hE i)).trans (μ.finite.nonnegative _)
    exact ((le_inf le_rfl hNonzero).trans_eq (namedUnitCut_nonzero_iff_positiveBit (hTyped i) hZero)).trans
      inf_le_right
  have hPositive : D ≤ rationalTag 0 ∈ᴮ P.mass {s} :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm hP) (namedIidCutProduct_positiveBit n C hTyped hUpper hPos).2.2
  have hMNull : D ≤ ({s} : bSet B) ∈ᴮ M := by
    have hOut : D ≤ (s ∈ᴮ T)ᶜ := inf_le_left.trans inf_le_right
    exact (le_inf (hDG.trans (namedInputDiffuse_singleton_null G S M |>.trans (iInf_le _ s)))
      (le_inf hs hOut)).trans bv_imp_elim
  have hZeroMass := (namedBorelOuterNull_borel_eq_zero_iff P hDG hM).mp hMNull
  have hb := bSet.mem_congr bSet.bv_refl hZeroMass hPositive
  rw [checkedCut_mem,if_neg (lt_irrefl (0 : ℚ))] at hb
  exact hb

#print axioms namedInputDiffuse_singleton_null
#print axioms namedTrainingGraph_singletonBorel
#print axioms namedTrainingGraph_diffuse_live
end A4CH
