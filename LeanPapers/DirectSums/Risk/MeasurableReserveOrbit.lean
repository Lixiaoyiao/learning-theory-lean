import LeanPapers.DirectSums.Risk.Exchangeable
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Measurable ranks in the finite permutation orbit of a reserve sample. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Z : Type*} {k : ℕ}

private abbrev PermCode (k : ℕ) := Fin (Fintype.card (Equiv.Perm (Fin k)))

private def permAt (k : ℕ) (j : PermCode k) : Equiv.Perm (Fin k) :=
  (Fintype.equivFin (Equiv.Perm (Fin k))).symm j

private def reservePermCode (s : Fin k → Z) (j : PermCode k) : Fin k → Z := s ∘ permAt k j

private def firstReserveCode (s : Fin k → Z) (j : PermCode k) : Prop :=
  ∀ l : PermCode k, l < j → reservePermCode s l ≠ reservePermCode s j

private theorem exists_firstReserveCode {s t : Fin k → Z} (ht : t ∈ sampleOrbit s) :
    ∃ j, firstReserveCode s j ∧ reservePermCode s j = t := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
  let U : Finset (PermCode k) := Finset.univ.filter (fun j => reservePermCode s j = s ∘ e)
  have hU : U.Nonempty := by
    refine ⟨Fintype.equivFin (Equiv.Perm (Fin k)) e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [reservePermCode,permAt]
  let j := U.min' hU
  have he := (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
  refine ⟨j,fun l hlt hl => ?_,he⟩
  have hlU : l ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.trans he⟩
  exact (not_lt_of_ge (Finset.min'_le U l hlU)) hlt

private theorem reserveCode_count_eq (s : Fin k → Z) (P : (Fin k → Z) → Prop) :
    (Finset.univ.filter (fun j : PermCode k => firstReserveCode s j ∧ P (reservePermCode s j))).card =
      ((sampleOrbit s).filter P).card := by
  let C := Finset.univ.filter (fun j : PermCode k => firstReserveCode s j ∧ P (reservePermCode s j))
  have hInj : Set.InjOn (reservePermCode s) (C : Set (PermCode k)) := by
    intro i hi j hj he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact (Finset.mem_filter.mp hj).2.1 i hij he
    · exact (Finset.mem_filter.mp hi).2.1 j hji he.symm
  have hImage : C.image (reservePermCode s) = (sampleOrbit s).filter P := by
    ext t
    constructor
    · intro ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨permAt k j,Finset.mem_univ _,rfl⟩,
        (Finset.mem_filter.mp hj).2.2⟩
    · intro ht
      obtain ⟨hs,hP⟩ := Finset.mem_filter.mp ht
      obtain ⟨j,hj,hEq⟩ := exists_firstReserveCode hs
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hEq.symm ▸ hP⟩,hEq⟩
  change C.card = _
  rw [← hImage,Finset.card_image_of_injOn hInj]

private theorem measurable_reservePermCode [MeasurableSpace Z] (j : PermCode k) :
    Measurable (fun s : Fin k → Z => reservePermCode s j) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (permAt k j i))

private theorem measurableSet_tuple_eq [MeasurableSpace Z] [MeasurableEq Z]
    {W : Type*} [MeasurableSpace W] {a b : W → Fin k → Z} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {s | a s = b s} := by
  rw [show {s | a s = b s} = ⋂ j : Fin k, {s | a s j = b s j} from by
    ext s
    simp [funext_iff]]
  exact MeasurableSet.iInter (fun j => measurableSet_eq_fun
    ((measurable_pi_apply j).comp ha) ((measurable_pi_apply j).comp hb))

private theorem measurableSet_firstReserveCode [MeasurableSpace Z] [MeasurableEq Z] (j : PermCode k) :
    MeasurableSet {s : Fin k → Z | firstReserveCode s j} := by
  have h : {s : Fin k → Z | firstReserveCode s j} =
      ⋂ l : PermCode k, ⋂ (_ : l < j), {s | reservePermCode s l ≠ reservePermCode s j} := by
    ext s
    simp [firstReserveCode]
  rw [h]
  exact MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun _ =>
    (measurableSet_tuple_eq (measurable_reservePermCode l) (measurable_reservePermCode j)).compl))

theorem measurable_reserveOrbitCount [MeasurableSpace Z] [MeasurableEq Z]
    (P : (Fin k → Z) → (Fin k → Z) → Prop)
    (hP : MeasurableSet {u : (Fin k → Z) × (Fin k → Z) | P u.1 u.2}) :
    Measurable (fun s : Fin k → Z => ((sampleOrbit s).filter (P s)).card) := by
  simp_rw [← reserveCode_count_eq,Finset.card_filter]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite ((measurableSet_firstReserveCode j).inter
    (hP.preimage (measurable_id.prodMk (measurable_reservePermCode j)))) measurable_const measurable_const

theorem measurable_reserveOrbitSize [MeasurableSpace Z] [MeasurableEq Z] :
    Measurable (fun s : Fin k → Z => (sampleOrbit s).card) := by
  simpa using (measurable_reserveOrbitCount (Z := Z) (k := k) (fun _ _ => True) (by simp))

/-- The rank of the observed reserve sample among the distinct arrangements
of its tuple. An injective real code supplies a Borel linear order. -/
def reserveRank (key : (Fin k → Z) → ℝ) (s : Fin k → Z) : ℕ :=
  ((sampleOrbit s).filter (fun t => key t < key s)).card

theorem measurable_reserveRank [MeasurableSpace Z] [MeasurableEq Z]
    {key : (Fin k → Z) → ℝ} (hKey : Measurable key) : Measurable (reserveRank key) :=
  measurable_reserveOrbitCount (fun s t => key t < key s)
    (measurableSet_lt (hKey.comp measurable_snd) (hKey.comp measurable_fst))

theorem reserveRank_lt_size (key : (Fin k → Z) → ℝ) (s : Fin k → Z) :
    reserveRank key s < (sampleOrbit s).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h => ?_⟩
  have hs : s ∈ (sampleOrbit s).filter (fun t => key t < key s) := h.symm ▸ mem_sampleOrbit_self s
  exact (lt_irrefl (key s)) (Finset.mem_filter.mp hs).2

private theorem reserveRank_strict_on_orbit (key : (Fin k → Z) → ℝ) {s t : Fin k → Z}
    (ht : t ∈ sampleOrbit s) (h : key s < key t) : reserveRank key s < reserveRank key t := by
  have he := sampleOrbit_eq_of_mem ht
  unfold reserveRank
  rw [he]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro u hu
    obtain ⟨hus,hKey⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hus,hKey.trans h⟩
  · intro hEq
    have hs : s ∈ (sampleOrbit s).filter (fun u => key u < key t) :=
      Finset.mem_filter.mpr ⟨mem_sampleOrbit_self s,h⟩
    have hs' : s ∈ (sampleOrbit s).filter (fun u => key u < key s) := hEq.symm ▸ hs
    exact (lt_irrefl (key s)) (Finset.mem_filter.mp hs').2

/-- Every rank in the orbit occurs exactly once among the distinct
orderings. The multiplication by stabilizer size belongs only to the
permutation average, not to this rank map. -/
def reserveRankEquiv (key : (Fin k → Z) → ℝ) (hKey : Function.Injective key) (s : Fin k → Z) :
    ↥(sampleOrbit s) ≃ Fin (sampleOrbit s).card := by
  let rank (t : sampleOrbit s) : Fin (sampleOrbit s).card :=
    ⟨reserveRank key t.val,(reserveRank_lt_size key t.val).trans_eq (congrArg Finset.card (sampleOrbit_eq_of_mem t.property))⟩
  have hinj : Function.Injective rank := by
    intro a b h
    apply Subtype.ext
    apply hKey
    have hr : reserveRank key a.val = reserveRank key b.val := congrArg Fin.val h
    have hb : b.val ∈ sampleOrbit a.val := (sampleOrbit_eq_of_mem a.property).symm ▸ b.property
    have ha : a.val ∈ sampleOrbit b.val := (sampleOrbit_eq_of_mem b.property).symm ▸ a.property
    exact le_antisymm
      (le_of_not_gt (fun hlt => (ne_of_lt (reserveRank_strict_on_orbit key ha hlt)) hr.symm))
      (le_of_not_gt (fun hlt => (ne_of_lt (reserveRank_strict_on_orbit key hb hlt)) hr))
  exact Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card rank).mpr
    ⟨hinj,by rw [Fintype.card_coe,Fintype.card_fin]⟩)

end LeanPapers.DirectSums.Risk
