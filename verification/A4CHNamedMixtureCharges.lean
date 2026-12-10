import A4CHNamedFiniteCutLaw
import A4CHNamedHahnEventOps
import A4CHFiniteCutLinear
import A4CHRationalFiniteGame

/-! The finite mixture of the named policies gives a genuine dominated
finitely additive charge on every named event, including restriction to
the success event of a target outside the prior's finite support. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedFiniteCutLaw_mono {Γ Δ : B} {Z σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) {U V : bSet B} (hΔ : Δ ≤ Γ)
    (hU : Δ ≤ U ∈ᴮ σ) (hV : Δ ≤ V ∈ᴮ σ) (hSub : Δ ≤ U ⊆ᴮ V) :
    Δ ≤ μ U ⊆ᴮ μ V := by
  let W := namedRelativeComplement V U
  have hW : Δ ≤ W ∈ᴮ σ := namedEventDifference_sigma (hΔ.trans hμ.sigma) hV hU
  have hD : Δ ≤ namedDisjointValue W U := namedEventDifference_disjoint Δ V U
  have hSum : Δ ≤ addCut (μ W) (μ U) =ᴮ μ (namedUnion₂ W U) :=
    (le_inf (le_inf hΔ (le_inf hW hU)) hD).trans (hμ.disjointAdd _ _)
  have he : Δ ≤ μ (namedUnion₂ W U) =ᴮ μ V :=
    (le_inf hΔ (namedEventDifference_union_of_subset hSub)).trans (hμ.congr _ _)
  have hZero : Δ ≤ checkedCut 0 ⊆ᴮ μ W := (le_inf hΔ hW).trans (hμ.nonnegative _)
  have hTyped : Δ ≤ μ U ∈ᴮ roundedCutCarrier B := (le_inf hΔ hU).trans (hμ.typed _)
  have hBase := le_addCut_of_nonnegative hTyped hZero
  have hResult : Δ ≤ addCut (μ U) (μ W) =ᴮ μ V :=
    bSet.bv_trans (le_top.trans (addCut_comm _ _)) (bSet.bv_trans hSum he)
  exact bSet.bv_rw'' hResult hBase bSet.B_ext_subset_right

theorem namedEventIntersection_congr {Γ : B} {U V C D : bSet B}
    (hU : Γ ≤ U =ᴮ V) (hC : Γ ≤ C =ᴮ D) :
    Γ ≤ namedEventIntersection U C =ᴮ namedEventIntersection V D := by
  have step {U V C D : bSet B} (hU : Γ ≤ U =ᴮ V) (hC : Γ ≤ C =ᴮ D) :
      Γ ≤ namedEventIntersection U C ⊆ᴮ namedEventIntersection V D := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedEventIntersection_mem,namedEventIntersection_mem]
    exact le_inf
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hU) (inf_le_right.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hC) (inf_le_right.trans inf_le_right))
  exact bSet.subset_ext (step hU hC) (step (bSet.bv_symm hU) (bSet.bv_symm hC))

def namedMixtureCharge {F : Type} [Fintype F] (w : RationalPrior F)
    (μ : bSet B → bSet B) (E : F → bSet B) (U : bSet B) : bSet B :=
  finiteWeightedCut w.mass (fun f => μ (namedEventIntersection U (E f)))

theorem namedMixtureCharge_dominated {F : Type} [Fintype F] {Γ Δ : B}
    {Z σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (w : RationalPrior F) (E : F → bSet B) (U : bSet B)
    (hΔ : Δ ≤ Γ) (hE : ∀ f, Δ ≤ E f ∈ᴮ σ) (hU : Δ ≤ U ∈ᴮ σ) :
    Δ ≤ namedMixtureCharge w μ E U ⊆ᴮ μ U := by
  have hUnder (f : F) : Δ ≤ μ (namedEventIntersection U (E f)) ⊆ᴮ μ U := by
    apply namedFiniteCutLaw_mono hμ hΔ
      (namedEventIntersection_sigma (hΔ.trans hμ.sigma) hU (hE f)) hU
    apply namedEvent_subset_of_mem
    intro z
    rw [namedEventIntersection_mem]
    exact inf_le_right.trans inf_le_left
  have he := finiteWeightedCut_const w.mass (μ U) w.nonneg w.total ((le_inf hΔ hU).trans (hμ.typed _))
  exact bSet.bv_rw'' he (finiteWeightedCut_mono w.mass _ _ hUnder) bSet.B_ext_subset_right

set_option maxHeartbeats 1250000 in
theorem namedMixtureCharge_finiteLaw {F : Type} [Fintype F] {Γ Δ : B}
    {Z σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (w : RationalPrior F) (E : F → bSet B)
    (hΔ : Δ ≤ Γ) (hE : ∀ f, Δ ≤ E f ∈ᴮ σ) :
    NamedFiniteCutLaw Δ Z σ (namedMixtureCharge w μ E) := by
  have hσ := hΔ.trans hμ.sigma
  have hInter {G : B} (hG : G ≤ Δ) (U : bSet B) (hU : G ≤ U ∈ᴮ σ) (f : F) :
      G ≤ namedEventIntersection U (E f) ∈ᴮ σ :=
    namedEventIntersection_sigma (hG.trans hσ) hU (hG.trans (hE f))
  have hTyped {G : B} (hG : G ≤ Δ) (U : bSet B) (hU : G ≤ U ∈ᴮ σ) (f : F) :
      G ≤ μ (namedEventIntersection U (E f)) ∈ᴮ roundedCutCarrier B :=
    (le_inf (hG.trans hΔ) (hInter hG U hU f)).trans (hμ.typed _)
  refine ⟨hσ,fun U => ?_,fun U => ?_,fun U => ?_,fun U V => ?_,?_,fun U V => ?_⟩
  · exact finiteWeightedCut_typed w.mass _ (hTyped inf_le_left U inf_le_right)
  · let G := Δ ⊓ (U ∈ᴮ σ)
    have h0 (f : F) : G ≤ checkedCut 0 ⊆ᴮ μ (namedEventIntersection U (E f)) :=
      (le_inf (inf_le_left.trans hΔ) (hInter inf_le_left U inf_le_right f)).trans (hμ.nonnegative _)
    have he : G ≤ finiteWeightedCut w.mass (fun _ => checkedCut 0) =ᴮ checkedCut 0 :=
      finiteWeightedCut_const _ _ w.nonneg w.total (le_top.trans (checkedCut_typed 0))
    have hlo : G ≤ finiteWeightedCut w.mass (fun _ => checkedCut 0) ⊆ᴮ namedMixtureCharge w μ E U :=
      finiteWeightedCut_mono w.mass _ _ h0
    exact bSet.bv_rw'' he hlo bSet.B_ext_subset_left
  · exact bSet.subset_trans' (namedMixtureCharge_dominated hμ w E U (inf_le_left.trans hΔ)
      (fun f => inf_le_left.trans (hE f)) inf_le_right)
      ((le_inf (inf_le_left.trans hΔ) inf_le_right).trans (hμ.bounded _))
  · apply finiteWeightedCut_congr
    intro f
    exact (le_inf (inf_le_left.trans hΔ) (namedEventIntersection_congr inf_le_right bSet.bv_refl)).trans
      (hμ.congr _ _)
  · have h0 (f : F) : Δ ≤ μ (namedEventIntersection ∅ (E f)) =ᴮ checkedCut 0 := by
      have he : Δ ≤ namedEventIntersection ∅ (E f) =ᴮ (∅ : bSet B) := by
        apply namedEvent_eq_of_mem
        intro z
        have hz : (z ∈ᴮ (∅ : bSet B)) = ⊥ := bot_unique (bSet.bot_of_mem_empty le_rfl)
        rw [namedEventIntersection_mem,hz,bot_inf_eq]
      exact bSet.bv_trans ((le_inf hΔ he).trans (hμ.congr _ _)) (hΔ.trans hμ.empty)
    exact bSet.bv_trans (finiteWeightedCut_congr _ _ _ h0)
      (finiteWeightedCut_const _ _ w.nonneg w.total (le_top.trans (checkedCut_typed 0)))
  · let G := Δ ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V
    have hG : G ≤ Δ := inf_le_left.trans inf_le_left
    let I (U : bSet B) (f : F) := namedEventIntersection U (E f)
    have hU : G ≤ U ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hV : G ≤ V ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hSum (f : F) : G ≤ addCut (μ (I U f)) (μ (I V f)) =ᴮ μ (I (namedUnion₂ U V) f) := by
      have hd : G ≤ namedDisjointValue (I U f) (I V f) := by
        apply le_iInf
        intro z
        rw [← deduction,namedEventIntersection_mem,namedEventIntersection_mem]
        exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ z)))
          (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
            (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans bv_imp_elim
      have he : G ≤ namedUnion₂ (I U f) (I V f) =ᴮ I (namedUnion₂ U V) f := by
        apply namedEvent_eq_of_mem
        intro z
        rw [namedUnion₂_mem,namedEventIntersection_mem,namedEventIntersection_mem,
          namedEventIntersection_mem,namedUnion₂_mem,inf_sup_right]
      exact bSet.bv_trans ((le_inf (le_inf (hG.trans hΔ) (le_inf (hInter hG U hU f) (hInter hG V hV f))) hd).trans
        (hμ.disjointAdd _ _)) ((le_inf (hG.trans hΔ) he).trans (hμ.congr _ _))
    exact bSet.bv_trans (bSet.bv_symm (finiteWeightedCut_add w.mass (fun f => μ (I U f)) (fun f => μ (I V f))
      w.nonneg (hTyped hG U hU) (hTyped hG V hV))) (finiteWeightedCut_congr _ _ _ hSum)

theorem namedMixtureCharge_total {F : Type} [Fintype F] {Γ Δ : B}
    {Z σ : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (w : RationalPrior F) (E : F → bSet B)
    (hΔ : Δ ≤ Γ) (hE : ∀ f, Δ ≤ E f ∈ᴮ σ) :
    Δ ≤ namedMixtureCharge w μ E Z =ᴮ finiteWeightedCut w.mass (fun f => μ (E f)) := by
  apply finiteWeightedCut_congr
  intro f
  have he : Δ ≤ namedEventIntersection Z (E f) =ᴮ E f := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedEventIntersection_mem]
    have hh : Δ ⊓ (z ∈ᴮ E f) ≤ z ∈ᴮ Z :=
      bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset (hΔ.trans hμ.sigma) (hE f))) inf_le_right
    rw [inf_left_comm,inf_eq_right.mpr hh,inf_comm]
  exact (le_inf hΔ he).trans (hμ.congr _ _)

#print axioms namedMixtureCharge_finiteLaw
#print axioms namedMixtureCharge_total

end A4CH
