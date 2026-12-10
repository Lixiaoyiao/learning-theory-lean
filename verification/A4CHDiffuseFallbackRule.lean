import A4CHDiffuseFallbackTestFirst

/-! The materialized diffuse fallback can be passed as an extensional
name-valued function to the internal majority predictor. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedDiffuseFallbackGraph_is_function {Γ : B} (S X Y atoms embed default : bSet B) (n : ℕ)
    (hTrain : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ S) ⟹ bSet.is_func s)
    (hEmbed : Γ ≤ bSet.is_func' X Y embed) (hD : Γ ≤ default ∈ᴮ Y) :
    Γ ≤ bSet.is_function S Y (namedDiffuseFallbackGraph S X Y atoms embed default n) := by
  let P (s y : bSet B) := diffuseFallbackValue X atoms embed default s y n
  let G := namedDiffuseFallbackGraph S X Y atoms embed default n
  have hMem (s y : bSet B) : (bSet.pair s y ∈ᴮ G) = ((s ∈ᴮ S) ⊓ (y ∈ᴮ Y)) ⊓ P s y :=
    namedDiffuseFallbackGraph_pair S X Y atoms embed default n s y
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro s
    apply le_iInf
    intro t
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction,hMem,hMem]
    let Δ := (Γ ⊓ ((((s ∈ᴮ S) ⊓ (y ∈ᴮ Y)) ⊓ P s y) ⊓ (((t ∈ᴮ S) ⊓ (z ∈ᴮ Y)) ⊓ P t z))) ⊓ (s =ᴮ t)
    change Δ ≤ y =ᴮ z
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hs : Δ ≤ s ∈ᴮ S :=
      inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    have hy : Δ ≤ P s y := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hz : Δ ≤ P s z := (le_inf (bSet.bv_symm inf_le_right)
      (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
        (diffuseFallbackValue_ext_training X atoms embed default z n t s)
    exact diffuseFallbackValue_single n ((le_inf (hΓ.trans (hTrain.trans (iInf_le _ s))) hs).trans bv_imp_elim)
      (hΓ.trans (hEmbed.trans inf_le_left)) hy hz
  · apply le_iInf
    intro s
    rw [← deduction]
    let Δ := Γ ⊓ (s ∈ᴮ S)
    have hT := diffuseFallbackValue_total (Γ := Δ) (s := s) (atoms := atoms) n
      (inf_le_left.trans (hEmbed.trans inf_le_right)) (inf_le_left.trans hD)
    refine (le_inf le_rfl hT).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    rw [hMem]
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf (le_inf
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))

/-- Select the single value of an internal graph wherever it is typed
and defined, and use the same default outside that guard. The resulting
name-valued term respects Boolean equality on all conditions. -/
theorem exists_guardedLookup {Γ : B} {D Y G default : bSet B} (hG : Γ ≤ bSet.is_func' D Y G) :
    ∃ f : bSet B → bSet B, (∀ q r, (q =ᴮ r) ≤ f q =ᴮ f r) ∧
      ∀ q, Γ ⊓ (q ∈ᴮ D) ≤ (f q ∈ᴮ Y) ⊓ (bSet.pair q (f q) ∈ᴮ G) := by
  let C (q : bSet B) := Γ ⊓ (q ∈ᴮ D)
  let V (q y : bSet B) := (y ∈ᴮ Y) ⊓ (bSet.pair q y ∈ᴮ G)
  let W (q y : bSet B) := (C q ⟹ V q y) ⊓ ((C q)ᶜ ⟹ (y =ᴮ default))
  have hGet (q : bSet B) : ∃ y, (⊤ : B) ≤ W q y := by
    have hT : C q ≤ ⨆ y : bSet B, V q y :=
      (le_inf (inf_le_left.trans ((hG.trans inf_le_right).trans (iInf_le _ q))) inf_le_right).trans bv_imp_elim
    have hW : bSet.B_ext (W q) :=
      bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const)
        (h₂ := bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_bv_eq_left))
    apply bSet.exists_convert _ hW
    rw [← (sup_compl_eq_top : C q ⊔ (C q)ᶜ = ⊤)]
    apply sup_le
    · refine (le_inf le_rfl hT).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro y
      apply le_iSup_of_le y
      apply le_inf
      · rw [← deduction]
        exact inf_le_left.trans inf_le_right
      · rw [← deduction]
        exact ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq inf_compl_eq_bot).trans bot_le
    · apply le_iSup_of_le default
      apply le_inf
      · rw [← deduction,inf_comm,inf_compl_eq_bot]
        exact bot_le
      · rw [← deduction]
        exact bSet.bv_refl
  choose f hF using hGet
  have hValue (q : bSet B) : C q ≤ V q (f q) :=
    (le_inf (le_top.trans ((hF q).trans inf_le_left)) le_rfl).trans bv_imp_elim
  have hDefault (q : bSet B) : (C q)ᶜ ≤ f q =ᴮ default :=
    (le_inf (le_top.trans ((hF q).trans inf_le_right)) le_rfl).trans bv_imp_elim
  refine ⟨f,?_,hValue⟩
  intro q r
  let e := (q =ᴮ r)
  have he : e = (e ⊓ C q) ⊔ (e ⊓ (C q)ᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change e ≤ _
  rw [he]
  apply sup_le
  · have hR : e ⊓ C q ≤ C r := le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr inf_le_left bSet.bv_refl (inf_le_right.trans inf_le_right))
    exact bSet.eq_of_is_func_of_eq (inf_le_right.trans (inf_le_left.trans (hG.trans inf_le_left))) inf_le_left
      (inf_le_right.trans ((hValue q).trans inf_le_right)) (hR.trans ((hValue r).trans inf_le_right))
  · have hR : e ⊓ (C q)ᶜ ≤ (C r)ᶜ := by
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      have hx : (e ⊓ (C q)ᶜ) ⊓ C r ≤ C q := le_inf (inf_le_right.trans inf_le_left)
        (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans inf_le_left)) bSet.bv_refl
          (inf_le_right.trans inf_le_right))
      exact (le_inf hx (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot
    exact bSet.bv_trans (inf_le_right.trans (hDefault q)) (bSet.bv_symm (hR.trans (hDefault r)))

theorem exists_namedDiffuseFallback {Γ : B} (S X Y atoms embed default : bSet B) (n : ℕ)
    (hTrain : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ S) ⟹ bSet.is_func s)
    (hEmbed : Γ ≤ bSet.is_func' X Y embed) (hD : Γ ≤ default ∈ᴮ Y) :
    ∃ f : bSet B → bSet B, (∀ q r, (q =ᴮ r) ≤ f q =ᴮ f r) ∧
      ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ (f s ∈ᴮ Y) ⊓ diffuseFallbackValue X atoms embed default s (f s) n := by
  obtain ⟨f,hCong,h⟩ := exists_guardedLookup (default := default)
    ((namedDiffuseFallbackGraph_is_function S X Y atoms embed default n hTrain hEmbed hD).trans inf_le_left)
  refine ⟨f,hCong,fun s => ?_⟩
  have hv := (h s).trans inf_le_right
  rw [namedDiffuseFallbackGraph_pair] at hv
  exact le_inf ((h s).trans inf_le_left) (hv.trans inf_le_right)

#print axioms namedDiffuseFallbackGraph_is_function
#print axioms exists_namedDiffuseFallback

end A4CH

