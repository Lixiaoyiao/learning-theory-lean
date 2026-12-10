import A4CHNamedBayesSupportRecode
import A4CHNamedFiniteCutLaw

/-! Actual named equality cells outside the valid iid support have zero
probability, once the observations and labels are read from the graphs. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedBayesPattern_subset (Z obs lab : bSet B) (t : Θ → bSet B) (p : BayesPattern Θ) :
    (⊤ : B) ≤ namedBayesPattern Z obs lab t p ⊆ᴮ Z := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction]
  unfold namedBayesPattern
  rw [namedFiniteBooleanCell_mem]
  exact inf_le_right.trans inf_le_left

set_option maxHeartbeats 1400000 in
/-- A non-equivalence pattern names the empty event for actual total
observation and label functions. -/
theorem namedBayesPattern_eq_empty_of_invalid {Γ : B} (Z obs lab : bSet B)
    (t : Θ → bSet B) (p : BayesPattern Θ) (hp : ¬p.Valid)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ z i, Γ ⊓ (z ∈ᴮ Z) ≤ ⨆ a : bSet B, bSet.pair (bSet.pair (t i) z) a ∈ᴮ obs)
    (hL : ∀ z i, Γ ⊓ (z ∈ᴮ Z) ≤ ⨆ y : bSet B, bSet.pair (bSet.pair (t i) z) y ∈ᴮ lab) :
    Γ ≤ namedBayesPattern Z obs lab t p =ᴮ (∅ : bSet B) := by
  apply namedSet_eq_of_pointwise_iff
  intro z
  let Δ := Γ ⊓ (z ∈ᴮ namedBayesPattern Z obs lab t p)
  have hΔ : Δ ≤ Γ := inf_le_left
  have hz : Δ ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset (le_top.trans (namedBayesPattern_subset Z obs lab t p)) inf_le_right
  have hAt (i : Θ) : ∃ a, Δ ≤ bSet.pair (bSet.pair (t i) z) a ∈ᴮ obs :=
    bSet.exists_convert ((le_inf hΔ hz).trans (hO z i)) bSet.B_ext_pair_mem_right
  have hLt (i : Θ) : ∃ y, Δ ≤ bSet.pair (bSet.pair (t i) z) y ∈ᴮ lab :=
    bSet.exists_convert ((le_inf hΔ hz).trans (hL z i)) bSet.B_ext_pair_mem_right
  choose a ha using hAt
  choose y hy using hLt
  have hbot : Δ = ⊥ := by
    by_contra hne
    exact hp (namedBayesPattern_valid hne Z obs lab t p z a y inf_le_right (hΔ.trans ho) (hΔ.trans hl) ha hy)
  exact (le_antisymm hbot.le bot_le).trans
    (le_antisymm ((inf_le_right : Γ ⊓ (z ∈ᴮ (∅ : bSet B)) ≤ _).trans (bSet.bot_of_mem_empty le_rfl)) bot_le).symm

theorem namedBayesPattern_mass_zero_of_invalid {Γ : B} (Z obs lab σ : bSet B)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (t : Θ → bSet B) (p : BayesPattern Θ) (hp : ¬p.Valid)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : ∀ z i, Γ ⊓ (z ∈ᴮ Z) ≤ ⨆ a : bSet B, bSet.pair (bSet.pair (t i) z) a ∈ᴮ obs)
    (hL : ∀ z i, Γ ⊓ (z ∈ᴮ Z) ≤ ⨆ y : bSet B, bSet.pair (bSet.pair (t i) z) y ∈ᴮ lab) :
    Γ ≤ μ (namedBayesPattern Z obs lab t p) =ᴮ checkedCut 0 :=
  bSet.bv_trans
    ((le_inf le_rfl (namedBayesPattern_eq_empty_of_invalid Z obs lab t p hp ho hl hO hL)).trans (hμ.congr _ _))
    hμ.empty

variable [Fintype Θ]

set_option maxHeartbeats 2200000 in
/-- At an actual named product point, all coordinate equality cells can
be located simultaneously; every nonzero branch realizes a valid tuple. -/
theorem namedIidPattern_cover_valid {Γ : B} (r : ℕ) (baseZ baseObs baseLab : Fin r → bSet B)
    (t a y : Fin r → Θ → bSet B) (z : Fin r → bSet B)
    (hBase : ∀ i, Γ ≤ z i ∈ᴮ baseZ i)
    (ho : ∀ i, Γ ≤ bSet.is_func (baseObs i)) (hl : ∀ i, Γ ≤ bSet.is_func (baseLab i))
    (hO : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (z i)) (a i θ) ∈ᴮ baseObs i)
    (hL : ∀ i θ, Γ ≤ bSet.pair (bSet.pair (t i θ) (z i)) (y i θ) ∈ᴮ baseLab i) :
    Γ ≤ ⨆ p : {p : Fin r → BayesPattern Θ // ∀ i, (p i).Valid},
      ⨅ i, z i ∈ᴮ namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) (p.val i) := by
  let F (i : Fin r) (p : BayesPattern Θ) :=
    (z i ∈ᴮ namedBayesPattern (baseZ i) (baseObs i) (baseLab i) (t i) p)
  have h : Γ ≤ ⨆ p : Fin r → BayesPattern Θ, ⨅ i, F i (p i) :=
    (le_iInf (fun i => (hBase i).trans_eq (namedBayesPattern_cover _ _ _ _ _))).trans (finite_choice_cover F)
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  let Δ := Γ ⊓ ⨅ i, F i (p i)
  have hΔ : Δ ≤ Γ := inf_le_left
  have hP (i : Fin r) : Δ ≤ F i (p i) := inf_le_right.trans (iInf_le _ i)
  by_cases hne : Δ = ⊥
  · exact hne.le.trans bot_le
  · have hp (i : Fin r) : (p i).Valid :=
      namedBayesPattern_valid hne (baseZ i) (baseObs i) (baseLab i) (t i) (p i) (z i) (a i) (y i)
        (hP i) (hΔ.trans (ho i)) (hΔ.trans (hl i))
        (fun θ => hΔ.trans (hO i θ)) (fun θ => hΔ.trans (hL i θ))
    exact le_iSup_of_le (⟨p,hp⟩ : {p : Fin r → BayesPattern Θ // ∀ i, (p i).Valid}) (le_iInf hP)

#print axioms namedBayesPattern_eq_empty_of_invalid
#print axioms namedBayesPattern_mass_zero_of_invalid
#print axioms namedIidPattern_cover_valid

end A4CH
