import A4CHNamedHahnPartitions
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The Hahn decomposition of the difference of two actual named
countably additive bounded charges, obtained from dyadically near
maximizing measurable events. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def hahnSlack (n : ℕ) : ℚ := (1/2:ℚ)^n / 2

private theorem hahnSlack_pos (n : ℕ) : 0 < hahnSlack n := by
  unfold hahnSlack
  positivity

private theorem hahnSlack_tail_sum (m n : ℕ) :
    (∑ i ∈ Finset.range n, hahnSlack (m+i)) ≤ (1/2:ℚ)^m := by
  have hEq (k : ℕ) :
      (∑ i ∈ Finset.range k, hahnSlack (m+i)) = (1/2:ℚ)^m-(1/2:ℚ)^(m+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,hahnSlack,Nat.add_succ,pow_succ]
      ring
  rw [hEq]
  exact sub_le_self _ (by positivity)

private theorem hahnSlack_eventually_small (m : ℕ) (δ : ℚ) (hδ : 0 < δ) :
    ∃ n : ℕ, m ≤ n ∧ hahnSlack n ≤ δ := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (1/2:ℚ) < 1 by norm_num)
  refine ⟨n+m,by omega,?_⟩
  unfold hahnSlack
  rw [pow_add]
  have hp : (1/2:ℚ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : (1/2:ℚ)^n * (1/2:ℚ)^m ≤ (1/2:ℚ)^n := mul_le_of_le_one_right (by positivity) hp
  linarith

private theorem disjoint_of_subset_complement {D : B} {X H E : bSet B}
    (hE : D ≤ E ⊆ᴮ namedRelativeComplement X H) :
    D ≤ namedDisjointValue H E := by
  unfold namedDisjointValue
  apply le_iInf
  intro z
  rw [← deduction]
  have hNot : D ⊓ ((z ∈ᴮ H) ⊓ (z ∈ᴮ E)) ≤ (z ∈ᴮ H)ᶜ := by
    have h := bSet.mem_of_mem_subset (inf_le_left.trans hE)
      (inf_le_right.trans inf_le_right : D ⊓ ((z ∈ᴮ H) ⊓ (z ∈ᴮ E)) ≤ z ∈ᴮ E)
    rw [namedRelativeComplement_mem] at h
    exact h.trans inf_le_right
  exact (le_inf (inf_le_right.trans inf_le_left) hNot).trans inf_compl_eq_bot.le

/-- An actual measurable Hahn-positive event for the difference of
two named charges, with pointwise setwise comparisons on both sides. -/
theorem exists_named_hahn_event {G : B} {X σ : bSet B}
    (charge ref : bSet B → bSet B)
    (hS : G ≤ sigmaFamilyValue X σ)
    (hC : NamedCountablyAdditiveCutCharge G σ charge)
    (hR : NamedCountablyAdditiveCutCharge G σ ref) :
    ∃ P : bSet B, G ≤ P ∈ᴮ σ ∧ ∀ U : bSet B,
      ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ P) ≤ ref U ⊆ᴮ charge U) ∧
      ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ namedRelativeComplement X P) ≤ charge U ⊆ᴮ ref U) := by
  have hAt (n : ℕ) : ∃ H : bSet B, G ≤ H ∈ᴮ σ ∧ ∀ U : bSet B,
      NamedCutSlackLE ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ H)) (ref U) (charge U) (hahnSlack n) ∧
      NamedCutSlackLE ((G ⊓ (U ∈ᴮ σ)) ⊓ namedDisjointValue H U) (charge U) (ref U) (hahnSlack n) := by
    obtain ⟨H,hH,hApprox⟩ := exists_named_approximate_hahn_event charge ref 1 (hahnSlack n) hS
      hC.toNamedBoundedCutCharge hR.toNamedBoundedCutCharge zero_lt_one le_rfl (hahnSlack_pos n)
    refine ⟨H,hH,fun U => ⟨?_,?_⟩⟩
    · exact namedCutSlackLE_eq (scaleCut_one (inf_le_left.trans (hR.typed U))) bSet.bv_refl (hApprox U).1
    · exact namedCutSlackLE_eq bSet.bv_refl (scaleCut_one (inf_le_left.trans (hR.typed U))) (hApprox U).2
  choose H hH hApprox using hAt
  let hole (n : ℕ) := namedRelativeComplement X (H n)
  let tail (m : ℕ) := namedIndexedUnion (fun i : ℕ => hole (m+i))
  let N := namedHahnIntersection X tail
  let P := namedRelativeComplement X N
  let F (m : ℕ) := namedRelativeComplement X (tail m)
  have hHole (n : ℕ) : G ≤ hole n ∈ᴮ σ := namedRelativeComplement_sigma hS (hH n)
  have hTail (m : ℕ) : G ≤ tail m ∈ᴮ σ := namedIndexedUnion_sigma _ hS (fun i => hHole (m+i))
  have hN : G ≤ N ∈ᴮ σ := namedHahnIntersection_sigma tail hS hTail
  have hP : G ≤ P ∈ᴮ σ := namedRelativeComplement_sigma hS hN
  have hF (m : ℕ) : G ≤ F m ∈ᴮ σ := namedRelativeComplement_sigma hS (hTail m)
  have hPF : G ≤ P ⊆ᴮ namedIndexedUnion F := by
    apply namedEvent_subset_of_mem
    intro z
    unfold P N F
    rw [namedRelativeComplement_mem,namedHahnIntersection_mem,namedIndexedUnion_mem,
      compl_inf,compl_iInf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,inf_iSup_eq']
    simpa only [namedRelativeComplement_mem] using (inf_le_right :
      G ⊓ (⨆ m : ℕ, (z ∈ᴮ X) ⊓ (z ∈ᴮ tail m)ᶜ) ≤ _)
  have hFH (m n : ℕ) (hmn : m ≤ n) : G ≤ F m ⊆ᴮ H n := by
    apply namedEvent_subset_of_mem
    intro z
    change G ⊓ (z ∈ᴮ namedRelativeComplement X (tail m)) ≤ z ∈ᴮ H n
    rw [namedRelativeComplement_mem,← compl_compl (z ∈ᴮ H n),
      le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    let D := (G ⊓ ((z ∈ᴮ X) ⊓ (z ∈ᴮ tail m)ᶜ)) ⊓ (z ∈ᴮ H n)ᶜ
    change D ≤ ⊥
    have hh : D ≤ z ∈ᴮ hole n := by
      rw [namedRelativeComplement_mem]
      exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right
    have ht : D ≤ z ∈ᴮ tail m := by
      unfold tail
      rw [namedIndexedUnion_mem]
      exact le_iSup_of_le (n-m) (by rwa [Nat.add_sub_of_le hmn])
    exact (le_inf ht (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  have hNT (m : ℕ) : G ≤ namedRelativeComplement X P ⊆ᴮ tail m := by
    apply namedEvent_subset_of_mem
    intro z
    unfold P N
    rw [namedRelativeComplement_mem,namedRelativeComplement_mem,namedHahnIntersection_mem]
    rw [compl_inf,compl_compl,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    exact inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ m)))
  refine ⟨P,hP,fun U => ⟨?_,?_⟩⟩
  · let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ P)
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
    have hCover : D ≤ U ⊆ᴮ namedIndexedUnion F := (le_inf inf_le_right (hDG.trans hPF)).trans bSet.subset_trans
    obtain ⟨E,hE,hEF,_,hDis,hEq⟩ := exists_named_disjoint_refinement_of_cover F (hDG.trans hS)
      hU (fun n => hDG.trans (hF n)) hCover
    have hEach (i : ℕ) : D ≤ ref (E i) ⊆ᴮ charge (E i) := by
      have hTypedC := (le_inf hDG (hE i)).trans (hC.typed (E i))
      have hTypedR := (le_inf hDG (hE i)).trans (hR.typed (E i))
      apply namedCutSlackLE_of_arbitrarily_small hTypedR hTypedC
      intro δ hδ
      obtain ⟨n,hin,hn⟩ := hahnSlack_eventually_small i δ hδ
      have hSub : D ≤ E i ⊆ᴮ H n := (le_inf (hEF i) (hDG.trans (hFH i n hin))).trans bSet.subset_trans
      have hContext : D ≤ (G ⊓ (E i ∈ᴮ σ)) ⊓ (E i ⊆ᴮ H n) :=
        le_inf (le_inf hDG (hE i)) hSub
      apply namedCutSlackLE_mono hTypedC hn
      intro q
      exact (inf_le_inf_right _ hContext).trans ((hApprox n (E i)).1 q)
    apply (namedCutSlackLE_zero_iff ((le_inf hDG hU).trans (hR.typed U))).mp
    apply namedCutSlackLE_eq ((le_inf hDG hEq).trans (hR.ext _ _)) ((le_inf hDG hEq).trans (hC.ext _ _))
    apply namedCutSlackLE_countable_events ref charge E (fun _ => 0) 0 hDG hS hR hC hE hDis
    · exact fun i => (namedCutSlackLE_zero_iff ((le_inf hDG (hE i)).trans (hR.typed (E i)))).mpr (hEach i)
    · intro n
      simp
  · let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ namedRelativeComplement X P)
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
    have hTypedC := (le_inf hDG hU).trans (hC.typed U)
    have hTypedR := (le_inf hDG hU).trans (hR.typed U)
    apply namedCutSlackLE_of_arbitrarily_small hTypedC hTypedR
    intro δ hδ
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hδ (show (1/2:ℚ) < 1 by norm_num)
    have hCover : D ≤ U ⊆ᴮ namedIndexedUnion (fun i : ℕ => hole (m+i)) :=
      (le_inf inf_le_right (hDG.trans (hNT m))).trans bSet.subset_trans
    obtain ⟨E,hE,hEF,_,hDis,hEq⟩ := exists_named_disjoint_refinement_of_cover
      (fun i : ℕ => hole (m+i)) (hDG.trans hS) hU (fun i => hDG.trans (hHole (m+i))) hCover
    apply namedCutSlackLE_mono hTypedR hm.le
    apply namedCutSlackLE_eq ((le_inf hDG hEq).trans (hC.ext _ _)) ((le_inf hDG hEq).trans (hR.ext _ _))
    apply namedCutSlackLE_countable_events charge ref E (fun i => hahnSlack (m+i)) ((1/2:ℚ)^m)
      hDG hS hC hR hE hDis
    · intro i q
      have hContext := le_inf (le_inf hDG (hE i)) (disjoint_of_subset_complement (hEF i))
      exact (inf_le_inf_right _ hContext).trans ((hApprox (m+i) (E i)).2 q)
    · exact hahnSlack_tail_sum m

#print axioms exists_named_hahn_event
end A4CH

