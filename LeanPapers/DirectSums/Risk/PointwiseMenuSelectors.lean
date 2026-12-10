import LeanPapers.DirectSums.Risk.PointwiseGraphDeviation

/-! Measurable finite-menu incidence and comparator selection for a pointwise loss core. -/

open MeasureTheory Filter
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Q X Y : Type*} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

private theorem menu_booleanLoss_measurable {f : X → Y} (hf : Measurable f) :
    Measurable (booleanLoss f) := by
  have he : booleanLoss f = (fun z : X × Y => if f z.1 = z.2 then false else true) := by
    funext z
    by_cases h : f z.1 = z.2 <;> simp [booleanLoss,h]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem exists_core_agreement_on_pool {H G : Set (X → Y)}
    (hCore : ∀ f ∈ H, ∃ seq : ℕ → ↥G, ∀ z, ∀ᶠ k in atTop,
      booleanLoss (seq k).val z = booleanLoss f z)
    {f : X → Y} (hf : f ∈ H) {m : ℕ} (z : Fin m → X × Y) :
    ∃ g ∈ G, ∀ i, booleanLoss g (z i) = booleanLoss f (z i) := by
  obtain ⟨seq,h⟩ := hCore f hf
  obtain ⟨k,hk⟩ := (eventually_all.mpr (fun i => h (z i))).exists
  exact ⟨(seq k).val,(seq k).property,hk⟩

/-- The finite Boolean table records exactly which loss patterns are realized
by the ambient class on the finitely many measurable menu queries. A query
may include any fixed finite layout of pool inputs and menu positions. -/
def menuIncidenceTable {m : ℕ} (H : Set (X → Y)) (z : Fin m → X × Y) : (Fin m → Bool) → Bool :=
  fun b => decide (∃ f ∈ H, ∀ i, booleanLoss f (z i) = b i)

/-- For a countable pointwise loss core, the entire finite incidence table
is jointly measurable, including on diffuse pool and menu data. -/
theorem measurable_menuIncidenceTable {H : Set (X → Y)}
    (hMeas : ∀ f ∈ H, Measurable f) (hSep : HasCountableLossCore H)
    {m : ℕ} (z : Q → Fin m → X × Y) (hz : ∀ i, Measurable (fun q => z q i)) :
    Measurable (fun q => menuIncidenceTable H (z q)) := by
  obtain ⟨G,hGH,hGc,hCore⟩ := hSep
  letI : Countable ↥G := Set.countable_coe_iff.mpr hGc
  apply measurable_pi_iff.mpr
  intro b
  have he : {q | ∃ f ∈ H, ∀ i, booleanLoss f (z q i) = b i} =
      ⋃ f : ↥G, ⋂ i, {q | booleanLoss f.val (z q i) = b i} := by
    ext q
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨f,hf,h⟩
      obtain ⟨g,hg,he⟩ := exists_core_agreement_on_pool hCore hf (z q)
      exact ⟨⟨g,hg⟩,fun i => (he i).trans (h i)⟩
    · rintro ⟨f,h⟩
      exact ⟨f.val,hGH f.property,h⟩
  have hE : MeasurableSet {q | ∃ f ∈ H, ∀ i, booleanLoss f (z q i) = b i} := by
    rw [he]
    exact MeasurableSet.iUnion (fun f => MeasurableSet.iInter (fun i =>
      (MeasurableSet.singleton (b i)).preimage ((menu_booleanLoss_measurable (hMeas _ (hGH f.property))).comp (hz i))))
  exact Measurable.ite hE measurable_const measurable_const

def finiteMenuScore {m : ℕ} (z : Fin m → X × Y) (w : Fin m → ℝ) (f : X → Y) : ℝ :=
  ∑ i, if booleanLoss f (z i) then 0 else w i

/-- Selecting the first maximum in a countable core yields a jointly
measurable representative of an optimal finite-menu comparator trace. -/
theorem exists_measurable_finiteMenu_maximizer {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ f ∈ H, Measurable f) (hSep : HasCountableLossCore H)
    {m : ℕ} (z : Q → Fin m → X × Y) (w : Q → Fin m → ℝ)
    (hz : ∀ i, Measurable (fun q => z q i)) (hw : ∀ i, Measurable (fun q => w q i)) :
    ∃ selector : Q → X → Y, Measurable (fun qx : Q × X => selector qx.1 qx.2) ∧
      (∀ q, selector q ∈ H) ∧ ∀ q f, f ∈ H → finiteMenuScore (z q) (w q) f ≤
        finiteMenuScore (z q) (w q) (selector q) := by
  obtain ⟨G,hGH,hGc,hCore⟩ := hSep
  have hG : G.Nonempty := by
    obtain ⟨f,hf⟩ := hH
    obtain ⟨seq,_⟩ := hCore f hf
    exact ⟨(seq 0).val,(seq 0).property⟩
  letI : Nonempty ↥G := hG.coe_sort
  letI : Countable ↥G := Set.countable_coe_iff.mpr hGc
  obtain ⟨f,hEnum⟩ := exists_surjective_nat ↥G
  let score (q : Q) (j : ℕ) := finiteMenuScore (z q) (w q) (f j).val
  let ok (q : Q) (k : ℕ) := ∀ j, score q j ≤ score q k
  have hOk (q : Q) : ∃ k, ok q k := by
    let g (b : Fin m → Bool) := ∑ i, if b i then 0 else w q i
    have hFin : (Set.range (score q)).Finite := (Set.finite_range g).subset (by
      rintro _ ⟨j,rfl⟩
      exact ⟨fun i => booleanLoss (f j).val (z q i),rfl⟩)
    obtain ⟨k,hk⟩ := (Set.range_nonempty (score q)).csSup_mem hFin
    exact ⟨k,fun j => (le_csSup hFin.bddAbove (Set.mem_range_self j)).trans_eq hk.symm⟩
  let pick (q : Q) := Nat.find (hOk q)
  have hScore (j : ℕ) : Measurable (fun q => score q j) := by
    unfold score finiteMenuScore
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite ((MeasurableSet.singleton true).preimage
      ((menu_booleanLoss_measurable (hMeas _ (hGH (f j).property))).comp (hz i))) measurable_const (hw i)
  have hPick : Measurable pick := by
    apply measurable_find
    intro k
    change MeasurableSet {q | ∀ j, score q j ≤ score q k}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hScore j) (hScore k))
  refine ⟨fun q => (f (pick q)).val,?_,fun q => hGH (f (pick q)).property,fun q h hh => ?_⟩
  · have he : Measurable (fun p : ℕ × X => (f p.1).val p.2) :=
      measurable_from_prod_countable_right (fun j => hMeas _ (hGH (f j).property))
    exact he.comp ((hPick.comp measurable_fst).prodMk measurable_snd)
  · obtain ⟨g,hg,hCompat⟩ := exists_core_agreement_on_pool hCore hh (z q)
    obtain ⟨k,hk⟩ := hEnum ⟨g,hg⟩
    have he : finiteMenuScore (z q) (w q) g = finiteMenuScore (z q) (w q) h := by
      unfold finiteMenuScore
      simp_rw [hCompat]
    have hle := Nat.find_spec (hOk q) k
    change finiteMenuScore (z q) (w q) (f k).val ≤ finiteMenuScore (z q) (w q) (f (pick q)).val at hle
    rw [hk,he] at hle
    exact hle

end LeanPapers.DirectSums.Risk
