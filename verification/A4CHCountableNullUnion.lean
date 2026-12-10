import A4CHLeastOccurrence

/-! A countable prefix of named events admits a single null exceptional set.
The result uses the sigma-ideal of the law being considered. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem checkedSequenceGraph {Γ : B} {N : bSet B} (F : ℕ → bSet B)
    (hF : ∀ k, Γ ≤ F k ∈ᴮ N) :
    ∃ f : bSet B, Γ ≤ bSet.is_func' bSet.omega N f ∧
      ∀ k : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat k) (F k) ∈ᴮ f := by
  let Ω : bSet B := bSet.omega
  let V (i : Ω.type) := F i.down
  have hc (i j : Ω.type) : (Ω.func i =ᴮ Ω.func j) ≤ V i =ᴮ V j := by
    by_cases h : i.down = j.down
    · change _ ≤ F i.down =ᴮ F j.down
      rw [h]
      exact bSet.bv_refl
    · have he : (Ω.func i =ᴮ Ω.func j) = ⊥ := bSet.of_nat_inj' h
      rw [he]
      exact bot_le
  let f := bSet.functionMk V hc
  have hEntry (k : ℕ) : (⊤ : B) ≤ bSet.pair (bSet.of_nat k) (F k) ∈ᴮ f :=
    bSet.functionMk_self (F := V) (h_congr := hc) (i := ULift.up k)
  refine ⟨f,le_inf (le_top.trans (bSet.functionMk_is_func V hc)) ?_,hEntry⟩
  let P (k : bSet B) : B := ⨆ A : bSet B, (A ∈ᴮ N) ⊓ (bSet.pair k A ∈ᴮ f)
  have hP : bSet.B_ext P :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
  change Γ ≤ ⨅ k : bSet B, (k ∈ᴮ Ω) ⟹ P k
  rw [omega_indexed_forall P hP]
  exact le_iInf fun k => le_iSup_of_le (F k) (le_inf (hF k) (le_top.trans (hEntry k)))

/-- The union of a checked natural family of actual null names is null. -/
theorem namedIndexedUnion_null {Γ : B} {N : bSet B} (F : ℕ → bSet B)
    (hN : Γ ≤ sigmaIdealClosureValue N)
    (hF : ∀ k, Γ ≤ F k ∈ᴮ N) : Γ ≤ namedIndexedUnion F ∈ᴮ N := by
  obtain ⟨f,hf,hEntry⟩ := checkedSequenceGraph F hF
  let U := namedIndexedUnion F
  have hU : Γ ≤ ⨅ z : bSet B, (z ∈ᴮ U) ⟹ seqUnionMemberValue f N z := by
    apply le_iInf
    intro z
    rw [← deduction,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro k
    exact le_iSup_of_le (F k) (le_inf (le_inf (inf_le_left.trans (hF k)) inf_le_right)
      (le_iSup_of_le (bSet.of_nat k) (le_inf bSet.of_nat_mem_omega (le_top.trans (hEntry k)))))
  exact (le_inf (((hN.trans inf_le_right).trans (iInf_le _ f)).trans (iInf_le _ U))
    (le_inf hf hU)).trans bv_imp_elim

/-- The actual union of the indexed sections of a relation on the named
carrier. The index family may include mixed names. -/
def namedBadUnion (Z U R : bSet B) : bSet B :=
  bSet.subset.mk (u := Z) (fun k =>
    ⨆ i : bSet B, (i ∈ᴮ U) ⊓ (bSet.pair i (Z.func k) ∈ᴮ R))

theorem namedBadUnion_mem (Z U R z : bSet B) :
    (z ∈ᴮ namedBadUnion Z U R) = (z ∈ᴮ Z) ⊓
      ⨆ i : bSet B, (i ∈ᴮ U) ⊓ (bSet.pair i z ∈ᴮ R) :=
  comprehension_mem_value Z _ (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)) z

private theorem selectNamedSurjection {Γ : B} {U H : bSet B}
    (h : Γ ≤ bSet.surjects_onto U H) : ∃ f : bSet B, Γ ≤ bSet.is_surj_onto U H f := by
  have he : bSet.B_ext (fun f => bSet.is_function U H f ⊓ bSet.is_surj U H f) :=
    bSet.B_ext_inf bSet.B_ext_is_function_right (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
  obtain ⟨f,hf⟩ := bSet.exists_convert (bSet.exists_surjection_of_surjects_onto h) he
  exact ⟨f,le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right)⟩

private theorem namedBadUnion_null_of_onto {Γ : B} {Z U R N f : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hf : Γ ≤ bSet.is_surj_onto bSet.omega U f)
    (hBad : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ U) ⟹
      ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ⨅ z : bSet B, ((z ∈ᴮ Z) ⊓ (bSet.pair i z ∈ᴮ R)) ⟹ (z ∈ᴮ F)) :
    Γ ≤ namedBadUnion Z U R ∈ᴮ N := by
  have hAt (k : ℕ) : ∃ i : bSet B, Γ ≤ (i ∈ᴮ U) ⊓ (bSet.pair (bSet.of_nat k) i ∈ᴮ f) := by
    have h := ((hf.trans inf_le_left).trans inf_le_right).trans (iInf_le _ (bSet.of_nat k))
    exact bSet.exists_convert ((le_inf h bSet.of_nat_mem_omega).trans bv_imp_elim)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose I hI using hAt
  let P (k : ℕ) (F : bSet B) : B := (F ∈ᴮ N) ⊓
    ⨅ z : bSet B, ((z ∈ᴮ Z) ⊓ (bSet.pair (I k) z ∈ᴮ R)) ⟹ (z ∈ᴮ F)
  have hP (k : ℕ) : bSet.B_ext (P k) := bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right)))
  have hFind (k : ℕ) : ∃ F : bSet B, Γ ≤ P k F := bSet.exists_convert
    ((le_inf (hBad.trans (iInf_le _ (I k))) ((hI k).trans inf_le_left)).trans bv_imp_elim) (hP k)
  choose F hF using hFind
  have hUnion := namedIndexedUnion_null F hN (fun k => (hF k).trans inf_le_left)
  apply (le_inf (((hN.trans inf_le_left).trans (iInf_le _ (namedIndexedUnion F))).trans
    (iInf_le _ (namedBadUnion Z U R))) (le_inf hUnion ?_)).trans bv_imp_elim
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,namedBadUnion_mem,namedIndexedUnion_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro i
  let Δ := Γ ⊓ ((z ∈ᴮ Z) ⊓ ((i ∈ᴮ U) ⊓ (bSet.pair i z ∈ᴮ R)))
  have hLook : Δ ≤ ⨆ k : ℕ, bSet.pair (bSet.of_nat k) i ∈ᴮ f := by
    rw [← omega_indexed_exists (fun k => bSet.pair k i ∈ᴮ f) bSet.B_ext_pair_mem_left]
    exact (le_inf (inf_le_left.trans ((hf.trans inf_le_right).trans (iInf_le _ i)))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim
  refine (le_inf le_rfl hLook).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  apply le_iSup_of_le k
  let Ξ := Δ ⊓ (bSet.pair (bSet.of_nat k) i ∈ᴮ f)
  have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
  have he : Ξ ≤ i =ᴮ I k := bSet.eq_of_is_func_of_eq (hΓ.trans (hf.trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl inf_le_right (hΓ.trans ((hI k).trans inf_le_right))
  exact (le_inf (hΓ.trans ((hF k).trans (inf_le_right.trans (iInf_le _ z))))
    (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      ((le_inf he (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
        (bSet.B_ext_pair_mem_left i (I k))))).trans bv_imp_elim

/-- Countability is internal. Every section can have its own null cover,
and a single internal null set covers the union of all these sections. -/
theorem namedBadUnion_null {Γ : B} {Z U R N : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hCount : Γ ≤ bSet.injects_into U bSet.omega)
    (hBad : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ U) ⟹
      ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ⨅ z : bSet B, ((z ∈ᴮ Z) ⊓ (bSet.pair i z ∈ᴮ R)) ⟹ (z ∈ᴮ F)) :
    Γ ≤ namedBadUnion Z U R ∈ᴮ N := by
  let e := bSet.exists_mem U
  have he : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [he]
  apply sup_le
  · obtain ⟨f,hf⟩ := selectNamedSurjection (bSet.surjects_onto_of_injects_into' (inf_le_left.trans hCount)
      (show Γ ⊓ e ≤ bSet.exists_mem U from inf_le_right))
    exact namedBadUnion_null_of_onto (inf_le_left.trans hN) hf (inf_le_left.trans hBad)
  · have hSub : Γ ⊓ eᶜ ≤ namedBadUnion Z U R ⊆ᴮ (∅ : bSet B) := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,namedBadUnion_mem]
      have hE : (Γ ⊓ eᶜ) ⊓ ((z ∈ᴮ Z) ⊓ ⨆ i : bSet B, (i ∈ᴮ U) ⊓ (bSet.pair i z ∈ᴮ R)) ≤ e :=
        inf_le_right.trans (inf_le_right.trans (iSup_le fun i =>
          le_iSup_of_le i inf_le_left))
      exact ((le_inf hE (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    exact (le_inf ((inf_le_left.trans (hN.trans inf_le_left)).trans ((iInf_le _ (∅ : bSet B)).trans
      (iInf_le _ (namedBadUnion Z U R)))) (le_inf (inf_le_left.trans hEmpty) hSub)).trans bv_imp_elim

theorem omegaOne_prefix_badUnion_null {Γ : B} {Z R N i : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hi : Γ ≤ i ∈ᴮ omegaOne)
    (hBad : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ i) ⟹
      ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ⨅ z : bSet B, ((z ∈ᴮ Z) ⊓ (bSet.pair j z ∈ᴮ R)) ⟹ (z ∈ᴮ F)) :
    Γ ≤ namedBadUnion Z i R ∈ᴮ N :=
  namedBadUnion_null hN hEmpty (bSet.injects_into_omega_of_mem_aleph_one_check hi) hBad

#print axioms namedIndexedUnion_null
#print axioms namedBadUnion_null
#print axioms omegaOne_prefix_badUnion_null

end A4CH
