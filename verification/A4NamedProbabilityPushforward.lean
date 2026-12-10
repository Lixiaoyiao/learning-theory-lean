import A4NamedFunctionPreimageBorel
import A4CHNamedProbabilityGraphRepresentation

/-! Push a named probability through an actual measurable function.
The transported graph's masses are its named inverse-image masses. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private genPreimage_empty from A4NamedFunctionPreimageBorel

theorem namedPreimage_indexedUnion {ι : Type} (f X : bSet B) (E : ι → bSet B) :
    (⊤ : B) ≤ namedPreimage f X (namedIndexedUnion E) =ᴮ namedIndexedUnion (fun i => namedPreimage f X (E i)) := by
  apply namedEvent_eq_of_mem
  intro x
  rw [top_inf_eq, top_inf_eq, namedPreimage_mem, namedIndexedUnion_mem]
  simp only [namedPreimage_mem,namedOutputIn,namedIndexedUnion_mem,iSup_inf_eq']
  rw [iSup_comm,inf_iSup_eq']

theorem namedPreimage_union₂ (f X U V : bSet B) :
    (⊤ : B) ≤ namedPreimage f X (namedUnion₂ U V) =ᴮ namedUnion₂ (namedPreimage f X U) (namedPreimage f X V) := by
  apply namedEvent_eq_of_mem
  intro x
  simp only [top_inf_eq,namedPreimage_mem,namedUnion₂_mem,namedOutputIn]
  rw [← inf_sup_left]
  apply congrArg ((x ∈ᴮ X) ⊓ ·)
  simp only [inf_sup_right]
  exact le_antisymm (iSup_le fun y => sup_le
    ((le_iSup (fun z : bSet B => (z ∈ᴮ U) ⊓ (bSet.pair x z ∈ᴮ f)) y).trans le_sup_left)
    ((le_iSup (fun z : bSet B => (z ∈ᴮ V) ⊓ (bSet.pair x z ∈ᴮ f)) y).trans le_sup_right))
    (sup_le (iSup_le fun y => le_iSup_of_le y le_sup_left) (iSup_le fun y => le_iSup_of_le y le_sup_right))

theorem namedPreimage_ambient {G : B} {f X Y : bSet B} (hf : G ≤ bSet.is_function X Y f) :
    G ≤ namedPreimage f X Y =ᴮ X := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedPreimage_mem]
  apply le_antisymm
  · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  · obtain ⟨y,hy,hxy⟩ := namedFunction_value_exists (inf_le_left.trans hf)
      (inf_le_right : G ⊓ (x ∈ᴮ X) ≤ x ∈ᴮ X)
    exact le_inf inf_le_left (le_inf inf_le_right (le_iSup_of_le y (le_inf hy hxy)))

theorem namedPreimage_disjoint {D : B} {f X Y U V : bSet B}
    (hf : D ≤ bSet.is_function X Y f) (hUV : D ≤ namedDisjointValue U V) :
    D ≤ namedDisjointValue (namedPreimage f X U) (namedPreimage f X V) := by
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  let E := D ⊓ ((x ∈ᴮ namedPreimage f X U) ⊓ (x ∈ᴮ namedPreimage f X V))
  have hE : E ≤ D := inf_le_left
  have h₁ : E ≤ x ∈ᴮ namedPreimage f X U := inf_le_right.trans inf_le_left
  have h₂ : E ≤ x ∈ᴮ namedPreimage f X V := inf_le_right.trans inf_le_right
  have hx : E ≤ x ∈ᴮ X := (h₁.trans_eq (namedPreimage_mem f X U x)).trans inf_le_left
  obtain ⟨y,_,hxy⟩ := namedFunction_value_exists (hE.trans hf) hx
  have hFunc : E ≤ bSet.is_func f := hE.trans (hf.trans (inf_le_left.trans inf_le_left))
  have e₁ := ((le_inf le_rfl h₁).trans_eq (namedPreimage_value_on hFunc hx hxy :
    E ⊓ (x ∈ᴮ namedPreimage f X U) = E ⊓ (y ∈ᴮ U))).trans inf_le_right
  have e₂ := ((le_inf le_rfl h₂).trans_eq (namedPreimage_value_on hFunc hx hxy :
    E ⊓ (x ∈ᴮ namedPreimage f X V) = E ⊓ (y ∈ᴮ V))).trans inf_le_right
  exact (le_inf (hE.trans (hUV.trans (iInf_le _ y))) (le_inf e₁ e₂)).trans bv_imp_elim

variable {G : B} {X Y σ τ g N f : bSet B}

theorem namedProbabilityPushforward_finite
    (μ : NamedProbabilityCutReading G X σ g N) (hf : G ≤ bSet.is_function X Y f)
    (hτ : G ≤ sigmaFamilyValue Y τ)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ) :
    NamedFiniteCutLaw G Y τ (μ.mass ∘ namedPreimage f X) := by
  let P := namedPreimage f X
  refine ⟨hτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U
    exact (le_inf inf_le_left (hPre U)).trans (μ.finite.typed _)
  · intro U
    exact (le_inf inf_le_left (hPre U)).trans (μ.finite.nonnegative _)
  · intro U
    exact (le_inf inf_le_left (hPre U)).trans (μ.finite.bounded _)
  · intro U V
    exact (le_inf inf_le_left (namedBorelPreimage_congr f X inf_le_right)).trans (μ.finite.congr _ _)
  · exact bSet.bv_trans ((le_inf le_rfl (le_top.trans (genPreimage_empty f X))).trans (μ.finite.congr _ _))
      μ.finite.empty
  · intro U V
    let D := G ⊓ ((U ∈ᴮ τ) ⊓ (V ∈ᴮ τ)) ⊓ namedDisjointValue U V
    have hD : D ≤ G := inf_le_left.trans inf_le_left
    have hU : D ≤ P U ∈ᴮ σ := (le_inf hD (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans (hPre U)
    have hV : D ≤ P V ∈ᴮ σ := (le_inf hD (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (hPre V)
    have hAdd := (le_inf (le_inf hD (le_inf hU hV)) (namedPreimage_disjoint (hD.trans hf) inf_le_right)).trans
      (μ.finite.disjointAdd _ _)
    exact bSet.bv_trans hAdd ((le_inf hD (bSet.bv_symm (hD.trans (le_top.trans (namedPreimage_union₂ f X U V))))).trans
      (μ.finite.congr _ _))

theorem namedProbabilityPushforward_countable
    (μ : NamedProbabilityCutReading G X σ g N) (hf : G ≤ bSet.is_function X Y f)
    (hτ : G ≤ sigmaFamilyValue Y τ)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ) :
    NamedCountablyAdditiveCutCharge G τ (μ.mass ∘ namedPreimage f X) := by
  apply (namedProbabilityPushforward_finite μ hf hτ hPre).toNamedCountablyAdditiveCutCharge
  intro D E hD hE hDisj
  let P := namedPreimage f X
  let F : ℕ → bSet B := P ∘ E
  have hF (i : ℕ) : D ≤ F i ∈ᴮ σ := (le_inf hD (hE i)).trans (hPre (E i))
  have hEq {U V : bSet B} (h : D ≤ U =ᴮ V) : D ≤ μ.mass U =ᴮ μ.mass V :=
    (le_inf hD h).trans (μ.finite.congr _ _)
  have hL : D ≤ μ.mass (P (namedIndexedUnion E)) =ᴮ μ.mass (namedIndexedUnion F) :=
    hEq (le_top.trans (namedPreimage_indexedUnion f X E))
  have hR (i : ℕ) : D ≤ μ.mass (namedChargePrefix F i) =ᴮ μ.mass (P (namedChargePrefix E i)) :=
    hEq (bSet.bv_symm (le_top.trans (namedPreimage_indexedUnion f X (fun j : Fin i => E j.val))))
  exact bSet.bv_trans hL (bSet.bv_trans
    (μ.countable.addCountable D F hD hF (fun i j hij => namedPreimage_disjoint (hD.trans hf) (hDisj i j hij)))
    (countableCutSup_congr_on hR))

theorem namedProbabilityPushforward_one (μ : NamedProbabilityCutReading G X σ g N)
    (hf : G ≤ bSet.is_function X Y f) :
    G ≤ μ.mass (namedPreimage f X Y) =ᴮ checkedCut 1 :=
  bSet.bv_trans ((le_inf le_rfl (namedPreimage_ambient hf)).trans (μ.finite.congr _ _)) μ.one

abbrev namedProbabilityPushforwardGraph
    (μ : NamedProbabilityCutReading G X σ g N) (f τ : bSet B) :=
  namedProbabilityGraphOfMass G τ (μ.mass ∘ namedPreimage f X)

def namedProbabilityPushforward (μ : NamedProbabilityCutReading G X σ g N)
    (hf : G ≤ bSet.is_function X Y f) (hτ : G ≤ sigmaFamilyValue Y τ)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ) :
    NamedProbabilityCutReading G Y τ (namedProbabilityPushforwardGraph μ f τ)
      (namedProbabilityZeroFamily τ (namedProbabilityPushforwardGraph μ f τ)) := by
  let m := μ.mass ∘ namedPreimage f X
  let hF := namedProbabilityPushforward_finite μ hf hτ hPre
  let hC := namedProbabilityPushforward_countable μ hf hτ hPre
  let h1 := namedProbabilityPushforward_one μ hf
  have hG := namedProbabilityGraphOfMass_is_probability hF hC h1
  exact ⟨m,hF,hC,namedProbabilityGraphOfMass_lookup hF,h1,fun U =>
    (le_inf inf_le_left (namedProbabilityGraphOfMass_lookup hF U)).trans (hG.null_iff U (m U))⟩

theorem namedProbabilityPushforward_is_probability (μ : NamedProbabilityCutReading G X σ g N)
    (hf : G ≤ bSet.is_function X Y f) (hτ : G ≤ sigmaFamilyValue Y τ)
    (hPre : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ) :
    NamedProbabilityCutGraph G Y τ (namedProbabilityPushforwardGraph μ f τ)
      (namedProbabilityZeroFamily τ (namedProbabilityPushforwardGraph μ f τ)) :=
  namedProbabilityGraphOfMass_is_probability (namedProbabilityPushforward_finite μ hf hτ hPre)
    (namedProbabilityPushforward_countable μ hf hτ hPre) (namedProbabilityPushforward_one μ hf)

#print axioms namedProbabilityPushforward
#print axioms namedProbabilityPushforward_is_probability

end A4CH