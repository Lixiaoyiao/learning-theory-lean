import A4BooleanDedekindCuts
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Signed lower tests and approximating maximizers for actual named event
masses. The selected measurable event is one name on the entire condition. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem sequence_bracket (w : ℕ → B) (n : ℕ) :
    w 0 ⊓ (w n)ᶜ ≤ ⨆ j : Fin n, w j.val ⊓ (w (j.val+1))ᶜ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s : B := ⨆ j : Fin (n+1), w j.val ⊓ (w (j.val+1))ᶜ
    have hOld : w 0 ⊓ (w n)ᶜ ≤ s := ih.trans (iSup_le fun j =>
      le_iSup_of_le (⟨j.val,j.isLt.trans (Nat.lt_succ_self _)⟩ : Fin (n+1)) le_rfl)
    have hNew : w n ⊓ (w (n+1))ᶜ ≤ s :=
      le_iSup_of_le (⟨n,Nat.lt_succ_self _⟩ : Fin (n+1)) le_rfl
    have hSplit (x y : B) : x = (x ⊓ y) ⊔ (x ⊓ yᶜ) := by
      rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    refine (congrArg (· ≤ s) (hSplit (w 0 ⊓ (w (n+1))ᶜ) (w n))).mpr ?_
    exact sup_le ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hNew)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hOld)

/-- Bounded rational Boolean threshold bits admit arbitrarily small brackets,
even when their transition point varies on the Boolean conditions. -/
theorem assignedRational_brackets {G : B} (w : ℚ → B) (a b ε : ℚ) (hε : 0 < ε)
    (ha : G ≤ w a) (hb : ∀ q : ℚ, b < q → G ≤ (w q)ᶜ) :
    G ≤ ⨆ p : ℚ, w p ⊓ (w (p+ε))ᶜ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/ε)
  let x : ℕ → ℚ := fun n => a + (n : ℚ)*ε
  have hN' : b < x N := by
    change b < a + (N : ℚ)*ε
    linarith [(div_lt_iff₀ hε).mp hN]
  have h0 : G ≤ w (x 0) := by simpa [x] using ha
  refine (le_inf h0 (hb (x N) hN')).trans ((sequence_bracket (w ∘ x) N).trans ?_)
  apply iSup_le
  intro j
  refine le_iSup_of_le (x j.val) ?_
  change w (x j.val) ⊓ (w (x (j.val+1)))ᶜ ≤ _
  have hx : x (j.val+1) = x j.val + ε := by simp [x,Nat.cast_add]; ring
  rw [hx]

/-- A strict lower test for a difference of two named real cuts. The
subtracted cut uses an upper rational witness. -/
def namedDifferenceAbove (C D : bSet B) (q : ℚ) : B :=
  ⨆ ab : {ab : ℚ × ℚ // q < ab.1-ab.2},
    (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D)ᶜ

theorem namedDifferenceAbove_mono (C D : bSet B) {p q : ℚ} (hpq : p ≤ q) :
    namedDifferenceAbove C D q ≤ namedDifferenceAbove C D p := by
  unfold namedDifferenceAbove
  exact iSup_le fun ab => le_iSup_of_le ⟨ab.val,hpq.trans_lt ab.property⟩ le_rfl

private theorem localMem_ext {G : B} (C : bSet B → bSet B) (r : ℚ)
    (hC : ∀ U V, G ⊓ (U =ᴮ V) ≤ C U =ᴮ C V) :
    bSet.B_ext (fun U => G ⊓ (rationalTag r ∈ᴮ C U)) := by
  intro U V
  apply le_inf (inf_le_right.trans inf_le_left)
  exact bSet.mem_congr bSet.bv_refl
    ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (hC U V))
    (inf_le_right.trans inf_le_right)

private theorem localNotMem_ext {G : B} (C : bSet B → bSet B) (r : ℚ)
    (hC : ∀ U V, G ⊓ (U =ᴮ V) ≤ C U =ᴮ C V) :
    bSet.B_ext (fun U => G ⊓ (rationalTag r ∈ᴮ C U)ᶜ) := by
  intro U V
  apply le_inf (inf_le_right.trans inf_le_left)
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have hAt : ((U =ᴮ V) ⊓ (G ⊓ (rationalTag r ∈ᴮ C U)ᶜ)) ⊓ (rationalTag r ∈ᴮ C V) ≤
      rationalTag r ∈ᴮ C U :=
    bSet.mem_congr bSet.bv_refl
      (bSet.bv_symm ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_left)).trans (hC U V))) inf_le_right
  exact (le_inf hAt (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

set_option maxHeartbeats 900000 in
theorem namedDifferenceAbove_ext {G : B} (C D : bSet B → bSet B) (q : ℚ)
    (hC : ∀ U V, G ⊓ (U =ᴮ V) ≤ C U =ᴮ C V)
    (hD : ∀ U V, G ⊓ (U =ᴮ V) ≤ D U =ᴮ D V) :
    bSet.B_ext (fun U => G ⊓ namedDifferenceAbove (C U) (D U) q) := by
  have hEq (U : bSet B) : G ⊓ namedDifferenceAbove (C U) (D U) q =
      ⨆ ab : {ab : ℚ × ℚ // q < ab.1-ab.2},
        (G ⊓ (rationalTag ab.val.1 ∈ᴮ C U)) ⊓ (G ⊓ (rationalTag ab.val.2 ∈ᴮ D U)ᶜ) := by
    unfold namedDifferenceAbove
    rw [inf_iSup_eq']
    apply iSup_congr
    intro ab
    ac_rfl
  intro U V
  change (U =ᴮ V) ⊓ (G ⊓ namedDifferenceAbove (C U) (D U) q) ≤
    G ⊓ namedDifferenceAbove (C V) (D V) q
  rw [hEq,hEq]
  have hExt (ab : {ab : ℚ × ℚ // q < ab.1-ab.2}) :
      bSet.B_ext (fun Z => (G ⊓ (rationalTag ab.val.1 ∈ᴮ C Z)) ⊓
        (G ⊓ (rationalTag ab.val.2 ∈ᴮ D Z)ᶜ)) :=
    bSet.B_ext_inf (localMem_ext C ab.val.1 hC) (localNotMem_ext D ab.val.2 hD)
  exact bSet.B_ext_iSup (h := hExt) U V

/-- The local lower envelope of the supremum of signed event masses. -/
def namedMassSupAbove (σ : bSet B) (above : bSet B → ℚ → B) (q : ℚ) : B :=
  ⨆ U : bSet B, (U ∈ᴮ σ) ⊓ above U q

/-- Boolean mixing gives one measurable event that comes within ε of
the supremum on the entire condition. Its rational lower witness may
vary across Boolean bands. -/
theorem exists_named_approximate_mass_maximizer (G : B) (σ : bSet B)
    (above : bSet B → ℚ → B) (a b ε : ℚ) (hε : 0 < ε)
    (ha : G ≤ namedMassSupAbove σ above a)
    (hb : ∀ q : ℚ, b < q → G ≤ (namedMassSupAbove σ above q)ᶜ)
    (hExt : ∀ q, bSet.B_ext (fun U => G ⊓ above U q)) :
    ∃ U : bSet B, G ≤ U ∈ᴮ σ ∧ G ≤ ⨆ q : ℚ,
      above U q ⊓ (namedMassSupAbove σ above (q+ε))ᶜ := by
  let good (U : bSet B) : B := (U ∈ᴮ σ) ⊓ ⨆ q : ℚ,
    (G ⊓ above U q) ⊓ (namedMassSupAbove σ above (q+ε))ᶜ
  have he : bSet.B_ext good := bSet.B_ext_inf bSet.B_ext_mem_left
    (bSet.B_ext_iSup (h := fun q => bSet.B_ext_inf (hExt q) bSet.B_ext_const))
  have hCover := assignedRational_brackets (namedMassSupAbove σ above) a b ε hε ha hb
  have hGood : G ≤ ⨆ U : bSet B, good U := by
    refine (le_inf le_rfl hCover).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro q
    unfold namedMassSupAbove
    rw [iSup_inf_eq,inf_iSup_eq']
    apply iSup_le
    intro U
    exact le_iSup_of_le U (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (le_iSup_of_le q (le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans inf_le_right))))
  obtain ⟨U,hU⟩ := bSet.maximum_principle good he
  rw [hU] at hGood
  refine ⟨U,hGood.trans inf_le_left,(hGood.trans inf_le_right).trans ?_⟩
  exact iSup_mono fun q => inf_le_inf_right _ inf_le_right

/-- Nonnegative unit-bounded named event masses give a bounded signed
difference, suitable for exact approximate-maximizer selection. -/
theorem exists_named_approximate_signed_mass_maximizer (G : B) (σ : bSet B)
    (charge law : bSet B → bSet B) (θ ε : ℚ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hε : 0 < ε)
    (hNonempty : G ≤ ⨆ U : bSet B, U ∈ᴮ σ)
    (hC0 : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ checkedCut 0 ⊆ᴮ charge U)
    (hC1 : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ⊆ᴮ checkedCut 1)
    (hL0 : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ checkedCut 0 ⊆ᴮ law U)
    (hL1 : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ law U ⊆ᴮ checkedCut 1)
    (hCExt : ∀ U V, G ⊓ (U =ᴮ V) ≤ charge U =ᴮ charge V)
    (hLExt : ∀ U V, G ⊓ (U =ᴮ V) ≤ law U =ᴮ law V) :
    let above := fun U : bSet B => namedDifferenceAbove (charge U) (scaleCut θ (law U))
    ∃ U : bSet B, G ≤ U ∈ᴮ σ ∧ G ≤ ⨆ q : ℚ,
      above U q ⊓ (namedMassSupAbove σ above (q+ε))ᶜ := by
  let above := fun U : bSet B => namedDifferenceAbove (charge U) (scaleCut θ (law U))
  apply exists_named_approximate_mass_maximizer G σ above (-2) 1 ε hε
  · refine (le_inf le_rfl hNonempty).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro U
    let D : B := G ⊓ (U ∈ᴮ σ)
    have hC : D ≤ rationalTag (-1/2) ∈ᴮ charge U :=
      bSet.mem_of_mem_subset (hC0 U) (by simp [checkedCut_mem]; norm_num)
    have hL : D ≤ (rationalTag 1 ∈ᴮ scaleCut θ (law U))ᶜ := by
      rw [scaleCut_mem hθ,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      have hAt := bSet.mem_of_mem_subset (inf_le_left.trans (hL1 U)) (inf_le_right :
        D ⊓ (rationalTag (1/θ) ∈ᴮ law U) ≤ rationalTag (1/θ) ∈ᴮ law U)
      have h' : (1 : ℚ) ≤ 1/θ := (le_div_iff₀ hθ).mpr (by linarith)
      simpa only [checkedCut_mem,if_neg (not_lt_of_ge h')] using hAt
    exact le_iSup_of_le U (le_inf inf_le_right
      (le_iSup_of_le ⟨(-1/2,1),by norm_num⟩ (le_inf hC hL)))
  · intro q hq
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    unfold namedMassSupAbove above namedDifferenceAbove
    rw [inf_iSup_eq']
    apply iSup_le
    intro U
    rw [inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro ab
    rcases ab with ⟨⟨a,b⟩,hab⟩
    let D : B := G ⊓ ((U ∈ᴮ σ) ⊓
      ((rationalTag a ∈ᴮ charge U) ⊓ (rationalTag b ∈ᴮ scaleCut θ (law U))ᶜ))
    change D ≤ ⊥
    have hD : D ≤ G ⊓ (U ∈ᴮ σ) := le_inf inf_le_left (inf_le_right.trans inf_le_left)
    by_cases hb : 0 ≤ b
    · have ha : 1 ≤ a := by linarith
      have hAt := bSet.mem_of_mem_subset (hD.trans (hC1 U))
        (inf_le_right.trans (inf_le_right.trans inf_le_left) : D ≤ rationalTag a ∈ᴮ charge U)
      simpa only [checkedCut_mem,if_neg (not_lt_of_ge ha)] using hAt
    · have hb' : b/θ < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hb) hθ
      have hAt : D ≤ rationalTag b ∈ᴮ scaleCut θ (law U) := by
        rw [scaleCut_mem hθ]
        exact bSet.mem_of_mem_subset (hD.trans (hL0 U))
          (by rw [checkedCut_mem,if_pos hb']; exact le_top)
      exact (le_inf hAt (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  · intro q
    exact namedDifferenceAbove_ext _ _ q hCExt (fun U V => scaleCut_congr θ (hLExt U V))

#print axioms exists_named_approximate_signed_mass_maximizer

end A4CH

