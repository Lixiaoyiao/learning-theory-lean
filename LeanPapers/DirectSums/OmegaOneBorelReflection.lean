import LeanPapers.DirectSums.OmegaOneCategoryTruth

/-! Reflection of category truth for Borel sets of named structures. -/

open Set Filter Topology MeasureTheory
open scoped Ordinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne.Enumeration

open NamedTags

private theorem club_inter {C D : Set Ordinal.{0}} (hC : IsClub C) (hD : IsClub D) :
    IsClub (C ∩ D) := by
  let f (i : ℕ) := if i = 0 then C else D
  have he : C ∩ D = ⋂ i, f i := by
    ext x
    constructor
    · rintro ⟨hc,hd⟩
      exact Set.mem_iInter.mpr (fun i => by by_cases h : i = 0 <;> simp [f,h,hc,hd])
    · intro h
      have h₀ := Set.mem_iInter.mp h 0
      have h₁ := Set.mem_iInter.mp h 1
      exact ⟨by simpa [f] using h₀,by simpa [f] using h₁⟩
  rw [he]
  exact IsClub.iInter_nat f (fun i => by by_cases h : i = 0 <;> simp [f,h,hC,hD])

private abbrev PrefixPredicate := Ordinal.{0} → List Node → Prop

private def Stable (P : PrefixPredicate) : Prop :=
  ∃ C, IsClub C ∧ ∀ a ∈ C, ω ≤ a → ∀ p, Good a p → (P Ω p ↔ P a p)

private def ExistsExtension (P : PrefixPredicate) : PrefixPredicate :=
  fun a p => ∃ q, p <+: q ∧ Good a q ∧ P a q

private def AllExtensions (P : PrefixPredicate) : PrefixPredicate :=
  fun a p => ∀ q, p <+: q → Good a q → P a q

private theorem Stable.congr {P Q : PrefixPredicate} (h : Stable P)
    (he : ∀ a, ω ≤ a → ∀ p, P a p ↔ Q a p) : Stable Q := by
  obtain ⟨C,hC,hP⟩ := h
  exact ⟨C,hC,fun a ha hω p hp => (he Ω omega0_lt_Ω.le p).symm.trans ((hP a ha hω p hp).trans (he a hω p))⟩

private theorem stable_constant (P : List Node → Prop) : Stable (fun _ p => P p) :=
  ⟨_,club_closed_under_finite_functions (fun _ _ => ⟨0,Ordinal.omega0_pos.trans omega0_lt_Ω⟩),
    fun _ _ _ _ _ => Iff.rfl⟩

private theorem Stable.not {P : PrefixPredicate} (h : Stable P) : Stable (fun a p => ¬ P a p) := by
  obtain ⟨C,hC,hP⟩ := h
  exact ⟨C,hC,fun a ha hω p hp => not_congr (hP a ha hω p hp)⟩

private theorem Stable.iUnion {P : ℕ → PrefixPredicate} (h : ∀ i, Stable (P i)) :
    Stable (fun a p => ∃ i, P i a p) := by
  choose C hC hP using h
  exact ⟨⋂ i, C i,IsClub.iInter_nat C hC,fun a ha hω p hp =>
    exists_congr (fun i => hP i a (Set.mem_iInter.mp ha i) hω p hp)⟩

private theorem Stable.existsExtension {P : PrefixPredicate} (h : Stable P) :
    Stable (ExistsExtension P) := by
  obtain ⟨C,hC,hP⟩ := h
  let R (_ : ℕ) (p q : List Node) := p <+: q ∧ q.Nodup ∧ P Ω q
  obtain ⟨D,hD,hR⟩ := club_reflects_list_exists R
  refine ⟨C ∩ D,club_inter hC hD,fun a ha hω p hp => ?_⟩
  constructor
  · rintro ⟨q,hpq,hq,hF⟩
    obtain ⟨r,hrBelow,hrpre,hrnd,hr⟩ := (hR a ha.2 0 p hp.2).mp ⟨q,hpq,hq.1,hF⟩
    have hr' : Good a r := ⟨hrnd,hrBelow⟩
    exact ⟨r,hrpre,hr',(hP a ha.1 hω r hr').mp hr⟩
  · rintro ⟨q,hpq,hq,hF⟩
    exact ⟨q,hpq,good_at_Ω hq,(hP a ha.1 hω q hq).mpr hF⟩

private theorem Stable.allExtensions {P : PrefixPredicate} (h : Stable P) :
    Stable (AllExtensions P) := by
  apply (h.not.existsExtension.not).congr
  intro a _ p
  constructor
  · intro hNo q hpq hq
    exact not_not.mp (fun hF => hNo ⟨q,hpq,hq,hF⟩)
  · intro hAll hNo
    obtain ⟨q,hpq,hq,hF⟩ := hNo
    exact hF (hAll q hpq hq)

/-- The tag of any injective sequence in the segment, including sequences
that do not yet enumerate the entire segment. -/
def tagOf (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)) (a : Ordinal.{0}) (e : Space a) : Tag :=
  encode S names (value e)

private theorem continuous_tagOf (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    (a : Ordinal.{0}) : Continuous (tagOf S names a) := by
  have hv (i : ℕ) : Continuous (fun e : Space a => e.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  apply continuous_pi
  intro x
  rcases x with ⟨i,k⟩ | ⟨i,j⟩ | i
  · exact (continuous_of_discreteTopology (f := fun u : Below a => names u.val k)).comp (hv i)
  · exact (continuous_of_discreteTopology
      (f := fun u : Below a × Below a => decide (u.1.val.val < u.2.val.val))).comp ((hv i).prodMk (hv j))
  · exact (continuous_of_discreteTopology (f := fun u : Below a => decide (u.val.val ∈ S))).comp (hv i)

private def ambient {a : Ordinal.{0}} (e : Space a) : Space Ω :=
  ⟨fun i => ⟨value e i,(value e i).property⟩,fun _ _ h => e.property
    (Subtype.ext (congrArg (fun u : Below Ω => u.val) h))⟩

private theorem good_of_ambient_cylinder {a : Ordinal.{0}} {e : Space a} {p : List Node}
    (hGood : Good Ω p) (hp : ambient e ∈ cylinder Ω p) : Good a p := by
  refine ⟨hGood.1,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  have he : value e i.val = p.get i := hp i
  rw [← he]
  exact (e.val i.val).property

private def TagForces (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)) (B : Set Tag) :
    PrefixPredicate := fun a => Forces (tagOf S names a ⁻¹' B)

private theorem stable_tag_open (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    {B : Set Tag} (hB : IsOpen B) : Stable (TagForces S names B) := by
  let P (p : List Node) := cylinder Ω p ⊆ tagOf S names Ω ⁻¹' B
  apply ((stable_constant P).existsExtension.allExtensions).congr
  intro a hω p
  unfold TagForces
  rw [forces_open_iff hω (hB.preimage (continuous_tagOf S names a))]
  constructor
  · intro h q hpq hq
    obtain ⟨r,hqr,hr,hall⟩ := h q hpq hq
    obtain ⟨e,he⟩ := cylinder_nonempty hω hr
    exact ⟨e,cylinder_subset_of_prefix hqr he,hall (show ambient e ∈ cylinder Ω r from he)⟩
  · intro h q hpq hq
    obtain ⟨e,he,hEB⟩ := h q hpq hq
    obtain ⟨r,hqr,hR,hEr,hSub⟩ :=
      exists_prefix_extension_in_open (hB.preimage (continuous_tagOf S names Ω))
        (show ambient e ∈ tagOf S names Ω ⁻¹' B from hEB)
        (show ambient e ∈ cylinder Ω q from he)
    exact ⟨r,hqr,good_of_ambient_cylinder hR hEr,hSub⟩

private theorem tag_preimage_baire (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    {B : Set Tag} (hB : MeasurableSet B) (a : Ordinal.{0}) :
    BaireMeasurableSet (tagOf S names a ⁻¹' B) := by
  borelize (Space a)
  exact ((continuous_tagOf S names a).measurable hB).baireMeasurableSet

/-- Every Borel set of named structures has the same comeager truth on a
club of ordinal segments as on the full first uncountable ordinal. -/
theorem borel_tag_reflects_on_club (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    {B : Set Tag} (hB : MeasurableSet B) :
    ∃ C, IsClub C ∧ ∀ a ∈ C, ω ≤ a → ∀ p, Good a p →
      (Forces (tagOf S names Ω ⁻¹' B) p ↔ Forces (tagOf S names a ⁻¹' B) p) := by
  change Stable (TagForces S names B)
  induction B,hB using MeasurableSet.induction_on_open with
  | isOpen U hU => exact stable_tag_open S names hU
  | compl B hB ih =>
    apply (ih.not.allExtensions).congr
    intro a hω p
    exact (forces_compl_iff hω (tag_preimage_baire S names hB a) p).symm
  | iUnion B _ hB ih =>
    apply ((Stable.iUnion ih).existsExtension.allExtensions).congr
    intro a hω p
    unfold TagForces
    rw [Set.preimage_iUnion]
    exact (forces_iUnion_iff hω _ (fun i => tag_preimage_baire S names (hB i) a) p).symm

end LeanPapers.DirectSums.OmegaOne.Enumeration
