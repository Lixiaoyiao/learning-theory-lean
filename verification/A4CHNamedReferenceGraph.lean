import A4CHNamedDominatedChargePort
import A4CHNamedMajorityRisk

/-! Read an actual internal probability graph into the finite and
countable named-cut law ports. Selection is local to each Boolean condition
and preserves graph evaluation, normalization, and the actual null family. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedFiniteCutLaw.toNamedBoundedCutCharge {G : B} {X σ : bSet B}
    {mass : bSet B → bSet B} (h : NamedFiniteCutLaw G X σ mass) :
    NamedBoundedCutCharge G σ mass :=
  ⟨h.typed,h.nonnegative,h.bounded,h.congr,h.disjointAdd⟩

theorem NamedFiniteCutLaw.on {G D : B} {X σ : bSet B} {mass : bSet B → bSet B}
    (h : NamedFiniteCutLaw G X σ mass) (hDG : D ≤ G) :
    NamedFiniteCutLaw D X σ mass :=
  ⟨hDG.trans h.sigma,fun U => (inf_le_inf_right _ hDG).trans (h.typed U),
    fun U => (inf_le_inf_right _ hDG).trans (h.nonnegative U),
    fun U => (inf_le_inf_right _ hDG).trans (h.bounded U),
    fun U V => (inf_le_inf_right _ hDG).trans (h.congr U V),hDG.trans h.empty,
    fun U V => (inf_le_inf_right _ (inf_le_inf_right _ hDG)).trans (h.disjointAdd U V)⟩

/-- The finite law port extends to the countable port once the exact
countable sum predicate for the selected law has been evaluated. -/
theorem NamedFiniteCutLaw.toNamedCountablyAdditiveCutCharge {G : B} {X σ : bSet B}
    {mass : bSet B → bSet B} (h : NamedFiniteCutLaw G X σ mass)
    (hCount : ∀ (D : B) (E : ℕ → bSet B), D ≤ G → (∀ n, D ≤ E n ∈ᴮ σ) →
      (∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j)) →
      D ≤ mass (namedIndexedUnion E) =ᴮ countableCutSup (fun n => mass (namedChargePrefix E n))) :
    NamedCountablyAdditiveCutCharge G σ mass := by
  refine ⟨h.toNamedBoundedCutCharge,h.empty,?_,hCount⟩
  intro U V
  let D := G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ (U ⊆ᴮ V)
  exact (h.on (show D ≤ G from inf_le_left.trans inf_le_left)).mono
    (inf_le_left.trans (inf_le_right.trans inf_le_left))
    (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right

/-- Select a value from a model function graph on each measurable band,
and use zero on the other bands. The full reading respects Boolean
equality of event names, also away from the graph's domain. -/
theorem exists_named_mass_reading_of_function {G : B} {σ graph : bSet B}
    (hFn : G ≤ bSet.is_function σ (roundedCutCarrier B) graph) :
    ∃ mass : bSet B → bSet B,
      (∀ U, G ⊓ (U ∈ᴮ σ) ≤ bSet.pair U (mass U) ∈ᴮ graph) ∧
      (∀ U, G ⊓ (U ∈ᴮ σ)ᶜ ≤ mass U =ᴮ checkedCut 0) ∧
      (∀ U V, G ⊓ (U =ᴮ V) ≤ mass U =ᴮ mass V) := by
  have hAt (U : bSet B) : ∃ w : bSet B,
      G ⊓ (U ∈ᴮ σ) ≤ bSet.pair U w ∈ᴮ graph ∧
      G ⊓ (U ∈ᴮ σ)ᶜ ≤ w =ᴮ checkedCut 0 := by
    let p (w : bSet B) : B := (w ∈ᴮ roundedCutCarrier B) ⊓ (bSet.pair U w ∈ᴮ graph)
    have he : bSet.B_ext p := bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right
    have hh : G ≤ (U ∈ᴮ σ) ⟹ ⨆ w : bSet B, p w :=
      hFn.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ U)))
    rw [← deduction] at hh
    obtain ⟨z,hz⟩ := bSet.maximum_principle p he
    rw [hz] at hh
    let d := U ∈ᴮ σ
    let w := bSet.two_term_mixture d dᶜ inf_compl_eq_bot z (checkedCut 0)
    have hw := bSet.mixing_lemma_two_term d dᶜ inf_compl_eq_bot z (checkedCut 0)
    refine ⟨w,?_,inf_le_right.trans hw.2⟩
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (inf_le_right.trans hw.1)))
      bSet.bv_refl (hh.trans inf_le_right)
  choose mass hRead hZero using hAt
  refine ⟨mass,hRead,hZero,fun U V => ?_⟩
  let D := G ⊓ (U =ᴮ V)
  let d := U ∈ᴮ σ
  have he : D = (D ⊓ d) ⊔ (D ⊓ dᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change D ≤ mass U =ᴮ mass V
  rw [he]
  apply sup_le
  · have hU : D ⊓ d ≤ U ∈ᴮ σ := inf_le_right
    have hV : D ⊓ d ≤ V ∈ᴮ σ :=
      bSet.mem_congr (inf_le_left.trans inf_le_right) bSet.bv_refl hU
    have hG : D ⊓ d ≤ G := inf_le_left.trans inf_le_left
    exact bSet.eq_of_is_func_of_eq (hG.trans (hFn.trans (inf_le_left.trans inf_le_left)))
      (inf_le_left.trans inf_le_right) ((le_inf hG hU).trans (hRead U)) ((le_inf hG hV).trans (hRead V))
  · have hU : D ⊓ dᶜ ≤ (U ∈ᴮ σ)ᶜ := inf_le_right
    have hV : D ⊓ dᶜ ≤ (V ∈ᴮ σ)ᶜ :=
      (le_inf (inf_le_left.trans inf_le_right) hU).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) U V)
    have hG : D ⊓ dᶜ ≤ G := inf_le_left.trans inf_le_left
    exact bSet.bv_trans ((le_inf hG hU).trans (hZero U))
      (bSet.bv_symm ((le_inf hG hV).trans (hZero V)))

/-- Exact graph-side measure properties used by the CH construction.
All values are actual model cuts tested at the graph's genuine lookup. -/
structure NamedProbabilityCutGraph (G : B) (X σ graph nulls : bSet B) : Prop where
  sigma : G ≤ sigmaFamilyValue X σ
  function : G ≤ bSet.is_function σ (roundedCutCarrier B) graph
  ambient : G ≤ X ∈ᴮ σ
  zero : G ≤ bSet.pair (∅ : bSet B) (checkedCut 0) ∈ᴮ graph
  one : G ≤ bSet.pair X (checkedCut 1) ∈ᴮ graph
  bounds : ∀ U m : bSet B, G ⊓ (bSet.pair U m ∈ᴮ graph) ≤
    (checkedCut 0 ⊆ᴮ m) ⊓ (m ⊆ᴮ checkedCut 1)
  disjointAdd : ∀ (D : B) (U V p q r : bSet B), D ≤ G → D ≤ namedDisjointValue U V →
    D ≤ bSet.pair U p ∈ᴮ graph → D ≤ bSet.pair V q ∈ᴮ graph → D ≤ bSet.pair (namedUnion₂ U V) r ∈ᴮ graph →
    D ≤ addCut p q =ᴮ r
  countableAdd : ∀ (D : B) (E : ℕ → bSet B) (r : bSet B) (p : ℕ → bSet B), D ≤ G →
    (∀ i j, i ≠ j → D ≤ namedDisjointValue (E i) (E j)) →
    (∀ n, D ≤ bSet.pair (namedChargePrefix E n) (p n) ∈ᴮ graph) →
    D ≤ bSet.pair (namedIndexedUnion E) r ∈ᴮ graph → D ≤ r =ᴮ countableCutSup p
  null_iff : ∀ U m : bSet B, G ⊓ (bSet.pair U m ∈ᴮ graph) ≤
    bihimp (U ∈ᴮ nulls) (m =ᴮ checkedCut 0)

/-- A selected external reading of the actual internal reference graph. -/
structure NamedProbabilityCutReading (G : B) (X σ graph nulls : bSet B) where
  mass : bSet B → bSet B
  finite : NamedFiniteCutLaw G X σ mass
  countable : NamedCountablyAdditiveCutCharge G σ mass
  lookup : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ bSet.pair U (mass U) ∈ᴮ graph
  one : G ≤ mass X =ᴮ checkedCut 1
  null_iff : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ bihimp (U ∈ᴮ nulls) (mass U =ᴮ checkedCut 0)

/-- Actual graph evaluation preserves the entire reference-law port on
the given forcing condition, including mass one and the named null family. -/
theorem NamedProbabilityCutGraph.exists_reading {G : B} {X σ graph nulls : bSet B}
    (h : NamedProbabilityCutGraph G X σ graph nulls) :
    Nonempty (NamedProbabilityCutReading G X σ graph nulls) := by
  obtain ⟨μ,hμ,_,hExt⟩ := exists_named_mass_reading_of_function h.function
  have hFun : G ≤ bSet.is_func graph := h.function.trans (inf_le_left.trans inf_le_left)
  have hEmp : G ≤ (∅ : bSet B) ∈ᴮ σ := h.sigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hBounds (U : bSet B) := (le_inf inf_le_left (hμ U)).trans (h.bounds U (μ U))
  have hFinite : NamedFiniteCutLaw G X σ μ := by
    refine ⟨h.sigma,?_,fun U => (hBounds U).trans inf_le_left,fun U => (hBounds U).trans inf_le_right,
      hExt,?_,?_⟩
    · intro U
      exact bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset (inf_le_left.trans (h.function.trans inf_le_right)) (hμ U))
    · exact bSet.eq_of_is_func_of_eq hFun bSet.bv_refl ((le_inf le_rfl hEmp).trans (hμ _)) h.zero
    · intro U V
      let D := G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V
      have hDG : D ≤ G := inf_le_left.trans inf_le_left
      have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_left)
      have hV : D ≤ V ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_right)
      have hW := namedUnion₂_sigma (hDG.trans h.sigma) hU hV
      exact h.disjointAdd D U V (μ U) (μ V) (μ (namedUnion₂ U V)) hDG inf_le_right
        ((le_inf hDG hU).trans (hμ U)) ((le_inf hDG hV).trans (hμ V))
        ((le_inf hDG hW).trans (hμ _))
  refine ⟨⟨μ,hFinite,hFinite.toNamedCountablyAdditiveCutCharge ?_,hμ,?_,?_⟩⟩
  · intro D E hDG hE hD
    have hW := namedIndexedUnion_sigma E (hDG.trans h.sigma) hE
    apply h.countableAdd D E _ _ hDG hD
    · exact fun n => (le_inf hDG (namedChargePrefix_sigma E n (hDG.trans h.sigma) hE)).trans (hμ _)
    · exact (le_inf hDG hW).trans (hμ _)
  · exact bSet.eq_of_is_func_of_eq hFun bSet.bv_refl ((le_inf le_rfl h.ambient).trans (hμ X)) h.one
  · exact fun U => (le_inf inf_le_left (hμ U)).trans (h.null_iff U (μ U))

/-- The selected law's strict rational test is the manuscript's graph
probability-above value on the entire event band. -/
theorem NamedProbabilityCutReading.above_eq {G : B} {X σ graph nulls : bSet B}
    (L : NamedProbabilityCutReading G X σ graph nulls)
    (hFn : G ≤ bSet.is_function σ (roundedCutCarrier B) graph) (U : bSet B) (q : ℚ) :
    (G ⊓ (U ∈ᴮ σ)) ⊓ namedProbabilityAbove graph (roundedCutCarrier B) U q =
      (G ⊓ (U ∈ᴮ σ)) ⊓ (rationalTag q ∈ᴮ L.mass U) := by
  let D : B := G ⊓ (U ∈ᴮ σ)
  have hFun : D ≤ bSet.is_func graph := inf_le_left.trans (hFn.trans (inf_le_left.trans inf_le_left))
  change D ⊓ (⨆ p : bSet B, ((p ∈ᴮ roundedCutCarrier B) ⊓ (bSet.pair U p ∈ᴮ graph)) ⊓
    (rationalTag q ∈ᴮ p)) = D ⊓ (rationalTag q ∈ᴮ L.mass U)
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    have hp : D ⊓ (((p ∈ᴮ roundedCutCarrier B) ⊓ (bSet.pair U p ∈ᴮ graph)) ⊓ (rationalTag q ∈ᴮ p)) ≤
        p =ᴮ L.mass U :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hFun) bSet.bv_refl
        (inf_le_right.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans (L.lookup U))
    exact bSet.mem_congr bSet.bv_refl hp (inf_le_right.trans inf_le_right)
  · exact le_inf inf_le_left (le_iSup_of_le (L.mass U)
      (le_inf (le_inf (inf_le_left.trans (L.finite.typed U)) (inf_le_left.trans (L.lookup U))) inf_le_right))

#print axioms exists_named_mass_reading_of_function
#print axioms NamedProbabilityCutGraph.exists_reading
#print axioms NamedProbabilityCutReading.above_eq
end A4CH

