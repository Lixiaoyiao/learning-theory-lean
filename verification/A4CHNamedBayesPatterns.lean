import A4CHNamedSigmaOps
import A4CHAtomicProbability
import A4CHAtomicSuccessSection

/-! Named finite Borel partitions by actual equality of the observations
and labels on a fixed finite family of targets. -/

open A4SectionRisk Lattice Set
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def graphAgreementValue (g a b z : bSet B) : B :=
  ⨆ y : bSet B, (bSet.pair (bSet.pair a z) y ∈ᴮ g) ⊓ (bSet.pair (bSet.pair b z) y ∈ᴮ g)

private theorem graphAgreementValue_ext (g a b : bSet B) :
    bSet.B_ext (graphAgreementValue g a b) := by
  let K (t z : bSet B) := bSet.pair t z
  have hExt (t y : bSet B) : bSet.B_ext (fun z => bSet.pair (K t z) y ∈ᴮ g) :=
    bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ g) (K t) bSet.B_ext_pair_mem_left
      (fun h => bSet.pair_congr bSet.bv_refl h)
  exact bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf (hExt a y) (hExt b y))

/-- The equality event is keyed by the two target graphs at the same
unlabeled joint training/test input. -/
def graphAgreementEvent (Z g a b : bSet B) : bSet B :=
  bSet.subset.mk (u := Z) (fun z => graphAgreementValue g a b (Z.func z))

theorem graphAgreementEvent_mem (Z g a b z : bSet B) :
    (z ∈ᴮ graphAgreementEvent Z g a b) = (z ∈ᴮ Z) ⊓ graphAgreementValue g a b z :=
  A4Borel.comprehension_mem_value _ _ (graphAgreementValue_ext g a b) z

/-- On a condition where both lookups have evaluated, the named agreement
event agrees with equality of the two actual results. -/
theorem graphAgreementValue_lookup_eq {Γ : B} (g a b z y w : bSet B)
    (hFun : Γ ≤ bSet.is_func g)
    (ha : Γ ≤ bSet.pair (bSet.pair a z) y ∈ᴮ g)
    (hb : Γ ≤ bSet.pair (bSet.pair b z) w ∈ᴮ g) :
    Γ ⊓ graphAgreementValue g a b z = Γ ⊓ (y =ᴮ w) := by
  unfold graphAgreementValue
  apply le_antisymm
  · rw [inf_iSup_eq']
    apply iSup_le
    intro u
    let Δ := Γ ⊓ ((bSet.pair (bSet.pair a z) u ∈ᴮ g) ⊓ (bSet.pair (bSet.pair b z) u ∈ᴮ g))
    have ha' : Δ ≤ y =ᴮ u := bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
      (inf_le_left.trans ha) (inf_le_right.trans inf_le_left)
    have hb' : Δ ≤ u =ᴮ w := bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
      (inf_le_right.trans inf_le_right) (inf_le_left.trans hb)
    exact le_inf inf_le_left (bSet.bv_trans ha' hb')
  · refine le_inf inf_le_left (le_iSup_of_le y (le_inf (inf_le_left.trans ha) ?_))
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm inf_le_right)) bSet.bv_refl (inf_le_left.trans hb)

variable {F : Type}

private def finiteCellValue (events : F → bSet B) (bits : F → Bool) (z : bSet B) : B :=
  ⨅ i, if bits i then (z ∈ᴮ events i) else (z ∈ᴮ events i)ᶜ

def namedFiniteBooleanCell (Z : bSet B) (events : F → bSet B) (bits : F → Bool) : bSet B :=
  bSet.subset.mk (u := Z) (fun k => finiteCellValue events bits (Z.func k))

theorem namedFiniteBooleanCell_mem (Z : bSet B) (events : F → bSet B) (bits : F → Bool) (z : bSet B) :
    (z ∈ᴮ namedFiniteBooleanCell Z events bits) =
      (z ∈ᴮ Z) ⊓ ⨅ i, if bits i then (z ∈ᴮ events i) else (z ∈ᴮ events i)ᶜ := by
  have hExt : bSet.B_ext (finiteCellValue events bits) := by
    apply bSet.B_ext_iInf
    intro i
    by_cases hi : bits i = true
    · simpa only [hi,if_true] using (bSet.B_ext_mem_left (y := events i))
    · simpa only [hi,if_false] using (bSet.B_ext_neg (h := bSet.B_ext_mem_left (y := events i)))
  exact A4Borel.comprehension_mem_value Z _ hExt z

theorem finiteBooleanChoice [Fintype F] (P : F → B) :
    (⊤ : B) ≤ ⨆ bits : F → Bool, ⨅ i, if bits i then P i else (P i)ᶜ := by
  let e := (Fintype.equivFin F).symm
  let f (i : F) (b : Bool) : B := if b then P i else (P i)ᶜ
  have ht (i : F) : (⊤ : B) ≤ ⨆ b : Bool, f i b := by
    rw [iSup_bool_eq]
    exact (sup_compl_eq_top (x := P i)).ge
  refine ((le_iInf (fun j => ht (e j))).trans (finite_choice_cover (f ∘ e))).trans ?_
  apply iSup_le
  intro bits
  apply le_iSup_of_le (bits ∘ e.symm)
  apply le_iInf
  intro i
  simpa only [Equiv.apply_symm_apply,Function.comp_apply,f] using
    (iInf_le (fun j => f (e j) (bits j)) (e.symm i))

theorem namedFiniteBooleanCell_cover [Fintype F] (Z : bSet B) (events : F → bSet B) (z : bSet B) :
    (z ∈ᴮ Z) = ⨆ bits : F → Bool, z ∈ᴮ namedFiniteBooleanCell Z events bits := by
  simp only [namedFiniteBooleanCell_mem]
  rw [← inf_iSup_eq']
  exact (inf_of_le_left (le_top.trans (finiteBooleanChoice (fun i => z ∈ᴮ events i)))).symm

theorem namedFiniteBooleanCell_disjoint (Z : bSet B) (events : F → bSet B) {p q : F → Bool} (hpq : p ≠ q) :
    (⊤ : B) ≤ namedDisjointValue (namedFiniteBooleanCell Z events p) (namedFiniteBooleanCell Z events q) := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hpq (funext h))
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,namedFiniteBooleanCell_mem,namedFiniteBooleanCell_mem]
  let a := (z ∈ᴮ events i)
  have hp := iInf_le (fun j => if p j then (z ∈ᴮ events j) else (z ∈ᴮ events j)ᶜ) i
  have hq := iInf_le (fun j => if q j then (z ∈ᴮ events j) else (z ∈ᴮ events j)ᶜ) i
  have h : (if p i then a else aᶜ) ⊓ (if q i then a else aᶜ) ≤ (⊥ : B) := by
    cases hp' : p i <;> cases hq' : q i <;> simp [hp',hq'] at hi ⊢
  exact (le_inf (inf_le_left.trans (inf_le_right.trans hp)) (inf_le_right.trans (inf_le_right.trans hq))).trans h

private theorem namedBooleanCell_sigma [Fintype F] {Γ : B} {Z σ : bSet B}
    (events : F → bSet B) (bits : F → Bool)
    (hσ : Γ ≤ A4Borel.sigmaFamilyValue Z σ) (hE : ∀ i, Γ ≤ events i ∈ᴮ σ) :
    Γ ≤ namedFiniteBooleanCell Z events bits ∈ᴮ σ := by
  let n := Fintype.card F
  let e := (Fintype.equivFin F).symm
  let opposite (i : F) := if bits i then namedRelativeComplement Z (events i) else events i
  let seq (k : ℕ) := if h : k < n then opposite (e ⟨k,h⟩) else ∅
  have hSeq (k : ℕ) : Γ ≤ seq k ∈ᴮ σ := by
    by_cases hk : k < n
    · unfold seq
      rw [dif_pos hk]
      let i := e ⟨k,hk⟩
      change Γ ≤ opposite i ∈ᴮ σ
      unfold opposite
      by_cases hi : bits i = true
      · rw [if_pos hi]
        exact namedRelativeComplement_sigma hσ (hE i)
      · rw [if_neg hi]
        exact hE i
    · unfold seq
      rw [dif_neg hk]
      exact hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hUnion := namedIndexedUnion_sigma seq hσ hSeq
  have hComp := namedRelativeComplement_sigma hσ hUnion
  let U := namedIndexedUnion seq
  have hComps (z : bSet B) : (z ∈ᴮ namedRelativeComplement Z U) = (z ∈ᴮ namedFiniteBooleanCell Z events bits) := by
    rw [namedRelativeComplement_mem,namedFiniteBooleanCell_mem]
    have hCover : (z ∈ᴮ U) = ⨆ i : F, z ∈ᴮ opposite i := by
      rw [namedIndexedUnion_mem]
      apply le_antisymm
      · apply iSup_le
        intro k
        by_cases hk : k < n
        · unfold seq
          rw [dif_pos hk]
          exact le_iSup (fun i : F => z ∈ᴮ opposite i) (e ⟨k,hk⟩)
        · unfold seq
          rw [dif_neg hk]
          exact (bSet.bot_of_mem_empty (le_rfl : (z ∈ᴮ (∅ : bSet B)) ≤ _)).trans bot_le
      · apply iSup_le
        intro i
        apply le_iSup_of_le (e.symm i).val
        unfold seq
        rw [dif_pos (e.symm i).isLt]
        change (z ∈ᴮ opposite i) ≤ (z ∈ᴮ opposite (e (e.symm i)))
        rw [Equiv.apply_symm_apply]
    rw [hCover,compl_iSup]
    let A := (z ∈ᴮ Z)
    have hP (i : F) : A ⊓ (z ∈ᴮ opposite i)ᶜ =
        A ⊓ (if bits i then (z ∈ᴮ events i) else (z ∈ᴮ events i)ᶜ) := by
      unfold opposite
      cases bits i
      · simp
      · rw [if_pos rfl,namedRelativeComplement_mem,if_pos rfl]
        change A ⊓ (A ⊓ (z ∈ᴮ events i)ᶜ)ᶜ = _
        rw [compl_inf,compl_compl,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    apply le_antisymm
    · exact le_inf inf_le_left (le_iInf fun i =>
        ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (hP i)).trans inf_le_right)
    · exact le_inf inf_le_left (le_iInf fun i =>
        ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (hP i).symm).trans inf_le_right)
  have hEq : Γ ≤ namedRelativeComplement Z U =ᴮ namedFiniteBooleanCell Z events bits := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => deduction.mp (inf_le_right.trans_eq (hComps z)))
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => deduction.mp (inf_le_right.trans_eq (hComps z).symm))
  exact bSet.mem_congr hEq bSet.bv_refl hComp

theorem namedFiniteBooleanCell_sigma [Fintype F] {Γ : B} {Z σ : bSet B}
    (events : F → bSet B) (bits : F → Bool) (hσ : Γ ≤ A4Borel.sigmaFamilyValue Z σ)
    (hE : ∀ i, Γ ≤ events i ∈ᴮ σ) : Γ ≤ namedFiniteBooleanCell Z events bits ∈ᴮ σ :=
  namedBooleanCell_sigma events bits hσ hE

abbrev BayesPattern (Θ : Type) := (Θ → Θ → Bool) × (Θ → Θ → Bool)

def namedBayesPattern {Θ : Type} (Z obs lab : bSet B) (target : Θ → bSet B) (pattern : BayesPattern Θ) : bSet B :=
  namedFiniteBooleanCell Z
    (fun q : Bool × Θ × Θ => graphAgreementEvent Z (if q.1 then obs else lab) (target q.2.1) (target q.2.2))
    (fun q => if q.1 then pattern.1 q.2.1 q.2.2 else pattern.2 q.2.1 q.2.2)

theorem namedBayesPattern_sigma {Θ : Type} [Fintype Θ] {Γ : B} {Z σ obs lab : bSet B}
    (target : Θ → bSet B) (pattern : BayesPattern Θ)
    (hσ : Γ ≤ A4Borel.sigmaFamilyValue Z σ)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (target i) (target j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (target i) (target j) ∈ᴮ σ) :
    Γ ≤ namedBayesPattern Z obs lab target pattern ∈ᴮ σ := by
  apply namedBooleanCell_sigma _ _ hσ
  rintro ⟨b,i,j⟩
  cases b
  · exact hLab i j
  · exact hObs i j

theorem namedBayesPattern_cover {Θ : Type} [Fintype Θ] (Z obs lab : bSet B)
    (target : Θ → bSet B) (z : bSet B) :
    (z ∈ᴮ Z) = ⨆ p : BayesPattern Θ, z ∈ᴮ namedBayesPattern Z obs lab target p := by
  let E (q : Bool × Θ × Θ) := graphAgreementEvent Z (if q.1 then obs else lab) (target q.2.1) (target q.2.2)
  apply le_antisymm _ (iSup_le fun p => (namedFiniteBooleanCell_mem Z E _ z).le.trans inf_le_left)
  rw [namedFiniteBooleanCell_cover Z E z]
  apply iSup_le
  intro bits
  let p : BayesPattern Θ := (fun i j => bits (true,i,j),fun i j => bits (false,i,j))
  apply le_iSup_of_le p
  have h : bits = (fun q : Bool × Θ × Θ => if q.1 then p.1 q.2.1 q.2.2 else p.2 q.2.1 q.2.2) := by
    funext q
    rcases q with ⟨b,i,j⟩
    cases b <;> rfl
  rw [h]

theorem namedBayesPattern_disjoint {Θ : Type} (Z obs lab : bSet B) (target : Θ → bSet B)
    {p q : BayesPattern Θ} (hpq : p ≠ q) :
    (⊤ : B) ≤ namedDisjointValue (namedBayesPattern Z obs lab target p) (namedBayesPattern Z obs lab target q) := by
  apply namedFiniteBooleanCell_disjoint
  intro h
  apply hpq
  exact Prod.ext (funext fun i => funext fun j => congrFun h (true,i,j))
    (funext fun i => funext fun j => congrFun h (false,i,j))

#print axioms graphAgreementValue_lookup_eq
#print axioms namedBayesPattern_sigma
#print axioms namedBayesPattern_cover
#print axioms namedBayesPattern_disjoint

end A4CH
