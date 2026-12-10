import A4CHConceptNames
import A4CHNamedProductReferenceProbability
import A4CHNamedGraphAgreementBorel
import A4CHCollapseGraphTargets

/-! Convert the actual preimage-based Borel concept condition to Borel
membership of the graph, using a countable separating test family. -/

open A4Borel Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem pair_mem_prod_value (s x A C : bSet B) :
    (bSet.pair s x ∈ᴮ bSet.prod A C) = (s ∈ᴮ A) ⊓ (x ∈ᴮ C) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

set_option maxHeartbeats 1800000 in
theorem namedConcept_graph_productBorel {G : B} {S X σ τ f : bSet B}
    (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hf : G ≤ bSet.is_function S X f) (hm : G ≤ conceptMeasurableValue f S σ τ)
    (C : ℕ → bSet B) (hC : ∀ n, G ≤ C n ∈ᴮ τ)
    (hSep : ∀ y z : bSet B, ((G ⊓ (y ∈ᴮ X)) ⊓ (z ∈ᴮ X)) ⊓
      (⨅ n : ℕ, biimp (y ∈ᴮ C n) (z ∈ᴮ C n)) ≤ y =ᴮ z) :
    G ≤ f ∈ᴮ namedProductBorel S X σ τ := by
  have hA (n : ℕ) : ∃ A : bSet B, G ≤ (A ∈ᴮ σ) ⊓ conceptPreimageValue f S (C n) A := by
    have h := (le_inf (hm.trans (iInf_le _ (C n))) (hC n)).trans bv_imp_elim
    exact bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_inf
        (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right)))))
  choose A hA using hA
  let E (n : ℕ) := namedUnion₂ (bSet.prod (A n) (C n))
    (bSet.prod (namedRelativeComplement S (A n)) (namedRelativeComplement X (C n)))
  let Z := bSet.prod S X
  let J := namedProductBorel S X σ τ
  let H := namedHahnIntersection Z E
  have hJ : G ≤ sigmaFamilyValue Z J := le_top.trans (generatedBorelName_sigmaFamily _ _)
  have hE (n : ℕ) : G ≤ E n ∈ᴮ J := namedUnion₂_sigma hJ
    (namedProductBorel_rectangle_measurable hσ hτ ((hA n).trans inf_le_left) (hC n))
    (namedProductBorel_rectangle_measurable hσ hτ
      (namedRelativeComplement_sigma hσ ((hA n).trans inf_le_left)) (namedRelativeComplement_sigma hτ (hC n)))
  have hMeas : G ≤ H ∈ᴮ J := namedHahnIntersection_sigma E hJ hE
  have hPair (s x : bSet B) :
      let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
      D ⊓ (bSet.pair s x ∈ᴮ H) = D ⊓ (bSet.pair s x ∈ᴮ f) := by
    let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
    have hG : D ≤ G := inf_le_left.trans inf_le_left
    have hS : D ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
    have hX : D ≤ x ∈ᴮ X := inf_le_right
    let y := bSet.function_eval (hG.trans hf) s hS
    have hy : D ≤ (y ∈ᴮ X) ⊓ (bSet.pair s y ∈ᴮ f) := bSet.function_eval_spec
    have hBit (n : ℕ) : D ⊓ (s ∈ᴮ A n) = D ⊓ (y ∈ᴮ C n) := by
      have ha := hG.trans ((hA n).trans (inf_le_right.trans (iInf_le _ s)))
      have hLoc (p q : B) (hpq : D ≤ biimp p q) : D ⊓ p = D ⊓ q :=
        le_antisymm (le_inf inf_le_left (deduction.mpr (hpq.trans biimp_mp)))
          (le_inf inf_le_left (deduction.mpr (hpq.trans biimp_mpr)))
      rw [hLoc _ _ ha,← inf_assoc,inf_eq_left.mpr hS,inf_iSup_eq']
      apply le_antisymm
      · apply iSup_le
        intro w
        let W := D ⊓ ((w ∈ᴮ C n) ⊓ (bSet.pair s w ∈ᴮ f))
        have hw : W ≤ w =ᴮ y := bSet.eq_of_is_func_of_eq
          (inf_le_left.trans (hG.trans (hf.trans (inf_le_left.trans inf_le_left))))
          bSet.bv_refl (inf_le_right.trans inf_le_right) (inf_le_left.trans (hy.trans inf_le_right))
        exact le_inf inf_le_left (bSet.mem_congr hw bSet.bv_refl (inf_le_right.trans inf_le_left))
      · exact le_iSup_of_le y (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hy.trans inf_le_right))))
    have hb (n : ℕ) : D ⊓ (bSet.pair s x ∈ᴮ E n) = D ⊓ biimp (y ∈ᴮ C n) (x ∈ᴮ C n) := by
      dsimp only [E]
      rw [namedUnion₂_mem,pair_mem_prod_value,pair_mem_prod_value,namedRelativeComplement_mem,namedRelativeComplement_mem]
      let a := s ∈ᴮ A n
      let b := x ∈ᴮ C n
      let c := y ∈ᴮ C n
      have hAnchor : D ⊓ (((s ∈ᴮ S) ⊓ aᶜ) ⊓ ((x ∈ᴮ X) ⊓ bᶜ)) = D ⊓ (aᶜ ⊓ bᶜ) := by
        exact le_antisymm (le_inf inf_le_left (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_right.trans inf_le_right)))) (le_inf inf_le_left
          (le_inf (le_inf (inf_le_left.trans hS) (inf_le_right.trans inf_le_left))
            (le_inf (inf_le_left.trans hX) (inf_le_right.trans inf_le_right))))
      have hBits (a b : B) : (a ⊓ b) ⊔ (aᶜ ⊓ bᶜ) = biimp a b := by
        rw [biimp,imp,imp,inf_sup_left,inf_sup_right,inf_sup_right,inf_compl_eq_bot,
          compl_inf_self,bot_sup_eq,sup_bot_eq,inf_comm a b]
        exact sup_comm _ _
      have hĆ (w : B) : D ⊓ (D ⊓ w)ᶜ = D ⊓ wᶜ := by
        rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
      have hNeg : D ⊓ aᶜ = D ⊓ cᶜ := by rw [← hĆ a,← hĆ c,hBit n]
      change D ⊓ ((a ⊓ b) ⊔ (((s ∈ᴮ S) ⊓ aᶜ) ⊓ ((x ∈ᴮ X) ⊓ bᶜ))) = D ⊓ biimp c b
      calc
        _ = (D ⊓ a) ⊓ b ⊔ (D ⊓ aᶜ) ⊓ bᶜ := by
          rw [inf_sup_left,hAnchor,inf_assoc D a b,inf_assoc D aᶜ bᶜ]
        _ = (D ⊓ c) ⊓ b ⊔ (D ⊓ cᶜ) ⊓ bᶜ := by
          rw [show D ⊓ a = D ⊓ c from hBit n,hNeg]
        _ = _ := by rw [inf_assoc D c b,inf_assoc D cᶜ bᶜ,← inf_sup_left,hBits]
    change D ⊓ (bSet.pair s x ∈ᴮ H) = D ⊓ (bSet.pair s x ∈ᴮ f)
    rw [namedHahnIntersection_mem,← inf_assoc,inf_eq_left.mpr (bSet.prod_mem hS hX),inf_iInf_of_local_eq hb]
    apply le_antisymm
    · have he := (le_inf (le_inf (le_inf (inf_le_left.trans hG) (inf_le_left.trans (hy.trans inf_le_left)))
        (inf_le_left.trans hX)) inf_le_right).trans (hSep y x)
      exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl
        (inf_le_left.trans (hy.trans inf_le_right)))
    · have he : D ⊓ (bSet.pair s x ∈ᴮ f) ≤ y =ᴮ x :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans (hG.trans (hf.trans (inf_le_left.trans inf_le_left))))
        bSet.bv_refl (inf_le_left.trans (hy.trans inf_le_right)) inf_le_right
      refine le_inf inf_le_left (le_iInf fun n => ?_)
      exact le_inf (deduction.mp (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right))
        (deduction.mp (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl inf_le_right))
  refine bSet.mem_congr ?_ bSet.bv_refl hMeas
  have hfSub : G ≤ f ⊆ᴮ Z := bSet.subset_prod_of_is_function hf
  have hHSub : G ≤ H ⊆ᴮ Z := sigmaEvent_subset hJ hMeas
  have step {U V : bSet B} (hU : G ≤ U ⊆ᴮ Z)
      (hAt : ∀ s x : bSet B, let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
        D ⊓ (bSet.pair s x ∈ᴮ U) = D ⊓ (bSet.pair s x ∈ᴮ V)) : G ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hz
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (((le_inf (le_inf (le_inf inf_le_left hs) hx) (bSet.mem_congr he bSet.bv_refl inf_le_right)).trans_eq
        (hAt s x)).trans inf_le_right)
  exact bSet.subset_ext (step hHSub hPair) (step hfSub (fun s x => (hPair s x).symm))

#print axioms namedConcept_graph_productBorel

end A4CH
