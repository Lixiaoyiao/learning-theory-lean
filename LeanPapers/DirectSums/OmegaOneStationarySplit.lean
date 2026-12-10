import Mathlib.SetTheory.Cardinal.Regular

/-! A stationary and co-stationary subset of the first uncountable ordinal. -/

open scoped Ordinal Cardinal

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne

abbrev Ω : Ordinal.{0} := (Cardinal.aleph 1).ord

/-- A club of the first uncountable ordinal is unbounded and closed under
suprema of countable nonempty sequences of its members. -/
def IsClub (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Set.Iio Ω ∧
    (∀ a < Ω, ∃ b ∈ C, a < b) ∧
    ∀ a : ℕ → Ordinal.{0}, (∀ n, a n ∈ C) → (⨆ n, a n) ∈ C

def Stationary (S : Set Ordinal.{0}) : Prop :=
  ∀ C, IsClub C → (S ∩ C).Nonempty

theorem IsClub.iInter_nat (C : ℕ → Set Ordinal.{0}) (hC : ∀ n, IsClub (C n)) :
    IsClub (⋂ n, C n) := by
  refine ⟨fun x hx => (hC 0).1 (Set.mem_iInter.mp hx 0),?_,?_⟩
  · intro a ha
    choose g hg hgt using (fun (n : ℕ) (x : Ordinal.{0}) (hx : x < Ω) => (hC n).2.1 x hx)
    let pick (n : ℕ) (x : Ordinal.{0}) := if hx : x < Ω then g n x hx else 0
    have hPick (n : ℕ) {x : Ordinal.{0}} (hx : x < Ω) : pick n x ∈ C n ∧ x < pick n x := by
      simpa only [pick,dif_pos hx] using And.intro (hg n x hx) (hgt n x hx)
    let aSeq : ℕ → Ordinal.{0} := Nat.rec a (fun _ x => ⨆ n, pick n x)
    have hSeq (n : ℕ) : aSeq n < Ω := by
      induction n with
      | zero => exact ha
      | succ n ih =>
        exact Ordinal.iSup_sequence_lt_omega_one (fun j => pick j (aSeq n))
          (fun j => (hC j).1 (hPick j ih).1)
    have hstep (m n : ℕ) : pick m (aSeq n) ≤ aSeq (n+1) :=
      Ordinal.le_iSup (fun j => pick j (aSeq n)) m
    have hEqual (m : ℕ) : (⨆ n, pick m (aSeq n)) = ⨆ n, aSeq n := by
      refine le_antisymm (Ordinal.iSup_le_iff.mpr (fun n => ?_)) (Ordinal.iSup_le_iff.mpr (fun n => ?_))
      · exact (hstep m n).trans (Ordinal.le_iSup aSeq (n+1))
      · exact (hPick m (hSeq n)).2.le.trans (Ordinal.le_iSup (fun j => pick m (aSeq j)) n)
    refine ⟨⨆ n, aSeq n,Set.mem_iInter.mpr (fun m => ?_),?_⟩
    · rw [← hEqual m]
      exact (hC m).2.2 (fun j => pick m (aSeq j)) (fun j => (hPick m (hSeq j)).1)
    · exact ((hPick 0 (hSeq 0)).2.trans_le (hstep 0 0)).trans_le (Ordinal.le_iSup aSeq 1)
  · intro a ha
    exact Set.mem_iInter.mpr (fun n => (hC n).2.2 a (fun k => Set.mem_iInter.mp (ha k) n))

private theorem countable_initialSegment {a : Ordinal.{0}} (ha : a < Ω) :
    Countable (Set.Iio a) := by
  have hc : a.card ≤ ℵ₀ :=
    le_of_not_gt (fun h => (not_le_of_gt (Cardinal.lt_ord.mp ha))
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp h))
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Ordinal.mk_Iio_ordinal,← Cardinal.lift_aleph0.{1,0}]
  exact Cardinal.lift_le.mpr hc

private theorem not_countable_omegaOne : ¬ Countable (Set.Iio Ω) := by
  intro h
  have hc := Cardinal.mk_le_aleph0_iff.mpr h
  rw [Ordinal.mk_Iio_ordinal,← Cardinal.lift_aleph0.{1,0},Cardinal.lift_le] at hc
  change ((Cardinal.aleph 1).ord).card ≤ ℵ₀ at hc
  rw [Cardinal.card_ord] at hc
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hc

private def ordinalIndex (a : Set.Iio Ω) : Set.Iio a.val ↪ ℕ :=
  Classical.choice (countable_iff_nonempty_embedding.mp (countable_initialSegment a.property))

private def indexCell (ξ : Set.Iio Ω) (n : ℕ) : Set Ordinal.{0} :=
  {a | ω ≤ a ∧ ∃ ha : a < Ω, ∃ hξ : ξ.val < a, ordinalIndex ⟨a,ha⟩ ⟨ξ.val,hξ⟩ = n}

private theorem exists_stationary_index (ξ : Set.Iio Ω) :
    ∃ n, Stationary (indexCell ξ n) := by
  classical
  by_contra h
  have hMiss (n : ℕ) : ∃ C, IsClub C ∧ ¬ (indexCell ξ n ∩ C).Nonempty := by
    have hn : ¬ Stationary (indexCell ξ n) := fun hs => h ⟨n,hs⟩
    by_contra hNo
    exact hn (fun C hC => not_not.mp (fun hMiss => hNo ⟨C,hC,hMiss⟩))
  choose C hClub hDisjoint using hMiss
  have hInter := IsClub.iInter_nat C hClub
  have hStart : max (ω : Ordinal.{0}) ξ.val < Ω :=
    max_lt (by simpa only [Ω,Cardinal.ord_aleph] using
      (Ordinal.omega0_lt_omega_one : (ω : Ordinal.{0}) < ω₁)) ξ.property
  obtain ⟨a,ha,hHigher⟩ := hInter.2.1 _ hStart
  have ha' : a < Ω := hInter.1 ha
  have hξ : ξ.val < a := (le_max_right _ _).trans_lt hHigher
  let n := ordinalIndex ⟨a,ha'⟩ ⟨ξ.val,hξ⟩
  exact hDisjoint n ⟨a,⟨(le_max_left _ _).trans hHigher.le,ha',hξ,rfl⟩,Set.mem_iInter.mp ha n⟩

/-- Ulam's common-index argument yields a stationary set with stationary
relative complement in the first uncountable ordinal. -/
theorem exists_stationary_costationary :
    ∃ S : Set Ordinal.{0}, S ⊆ Set.Iio Ω ∧ Stationary S ∧ Stationary (Set.Iio Ω \ S) := by
  classical
  choose index hIndex using exists_stationary_index
  have hNot : ¬ Function.Injective index := fun h => not_countable_omegaOne h.countable
  obtain ⟨ξ,η,hEq,hNe⟩ := Function.not_injective_iff.mp hNot
  refine ⟨indexCell ξ (index ξ),?_,hIndex ξ,fun C hC => ?_⟩
  · rintro a ⟨_,ha,_,_⟩
    exact ha
  · obtain ⟨a,ha,hAC⟩ := hIndex η C hC
    obtain ⟨hwa,hlt,hη,heη⟩ := ha
    refine ⟨a,⟨hlt,fun hξcell => ?_⟩,hAC⟩
    obtain ⟨_,_,hξ,heξ⟩ := hξcell
    have he : ordinalIndex ⟨a,hlt⟩ ⟨ξ.val,hξ⟩ = ordinalIndex ⟨a,hlt⟩ ⟨η.val,hη⟩ :=
      heξ.trans (hEq.trans heη.symm)
    have he' : ξ.val = η.val :=
      congrArg (fun k : Set.Iio a => k.val) ((ordinalIndex ⟨a,hlt⟩).injective he)
    exact hNe (Subtype.ext he')

end LeanPapers.DirectSums.OmegaOne
