import LeanPapers.DirectSums.Lists
import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Set.Finite.Basic

/-! Compactness of fixed-width, fixed-state compression decoders. -/

namespace LeanPapers.DirectSums.Lists

universe u v

private abbrev Decisions (X : Type u) (Y : Type v) (State : Type) :=
  List (X × Y) → State → X → Y → Bool

private def boundedDecisions {X : Type u} {Y : Type v} {State : Type} (w : ℕ) :
    Set (Decisions X Y State) :=
  {D | ∀ M s x (L : Finset Y), (∀ y ∈ L, D M s x y = true) → L.card ≤ w}

private def includes {X : Type u} {Y : Type v} {State : Type}
    (M : List (X × Y)) (s : State) (r : X × Y) : Set (Decisions X Y State) :=
  {D | D M s r.1 r.2 = true}

private theorem includes_clopen {X : Type u} {Y : Type v} {State : Type}
    (M : List (X × Y)) (s : State) (r : X × Y) :
    IsClopen (includes M s r) := by
  let ev : Decisions X Y State → Bool := fun D => D M s r.1 r.2
  have h : Continuous ev := by dsimp [ev]; fun_prop
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage h,(isOpen_discrete ({true} : Set Bool)).preimage h⟩

private theorem boundedDecisions_closed {X : Type u} {Y : Type v} {State : Type} (w : ℕ) :
    IsClosed (boundedDecisions (X := X) (Y := Y) (State := State) w) := by
  classical
  let V (M : List (X × Y)) (s : State) (x : X) (L : Finset Y) : Set (Decisions X Y State) :=
    if L.card ≤ w then Set.univ else (⋂ y : ↥L, includes M s (x,y.val))ᶜ
  have hv (M s x L) : IsClosed (V M s x L) := by
    unfold V
    split
    · exact isClosed_univ
    · exact (isOpen_iInter_of_finite (fun (y : ↥L) => (includes_clopen M s (x,y.val)).2)).isClosed_compl
  have he : boundedDecisions (X := X) (Y := Y) (State := State) w = ⋂ M, ⋂ s, ⋂ x, ⋂ L, V M s x L := by
    ext D
    simp only [boundedDecisions,Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h M s x L
      by_cases hw : L.card ≤ w
      · simp [V,hw]
      · simp only [V,if_neg hw,Set.mem_compl_iff,Set.mem_iInter]
        exact fun hbad => hw (h M s x L (fun y hy => hbad ⟨y,hy⟩))
    · intro h M s x L hFit
      by_contra hw
      have he := h M s x L
      simp only [V,if_neg hw,Set.mem_compl_iff,Set.mem_iInter] at he
      exact he (fun y => hFit y.val y.property)
  rw [he]
  exact isClosed_iInter (fun M => isClosed_iInter (fun s => isClosed_iInter
    (fun x => isClosed_iInter (fun L => hv M s x L))))

private noncomputable def fitsSample {X : Type u} {Y : Type v} {State : Type}
    (d : ℕ) (S : Finset (X × Y)) : Set (Decisions X Y State) := by
  classical
  exact ⋃ M : ↥(shortLists S d), ⋃ s : State, ⋂ r : ↥S, includes M.val s r.val

private theorem fitsSample_closed {X : Type u} {Y : Type v} {State : Type} [Finite State]
    (d : ℕ) (S : Finset (X × Y)) :
    IsClosed (fitsSample (State := State) d S) := by
  classical
  unfold fitsSample
  exact isClosed_iUnion_of_finite (fun M => isClosed_iUnion_of_finite (fun s =>
    isClosed_iInter (fun r => (includes_clopen M.val s r.val).1)))

private theorem shortLists_spec {A : Type*} [DecidableEq A] (S : Finset A) :
    ∀ (d : ℕ) (M : List A), M ∈ shortLists S d → M.length ≤ d ∧ (∀ r ∈ M, r ∈ S) := by
  intro d
  induction d with
  | zero => intro M h; simp [shortLists] at h; subst M; simp
  | succ d ih =>
    intro M h
    rw [shortLists] at h
    rcases Finset.mem_insert.mp h with rfl | hm
    · simp
    · obtain ⟨⟨r,L⟩,hrL,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hr,hL⟩ := Finset.mem_product.mp hrL
      obtain ⟨hlen,hSub⟩ := ih L hL
      exact ⟨by simpa using Nat.succ_le_succ hlen,fun t ht =>
        (List.mem_cons.mp ht).elim (fun he => he.symm ▸ hr) (fun hm => hSub _ hm)⟩

/-- A single scheme exists if every finite universe of records admits
one common decoder for all of its realizable subsamples, with the same
width, record budget and finite auxiliary-state type. -/
theorem compressible_of_local_decoders {X : Type u} {Y : Type v} {State : Type}
    [Finite State] (F : PartialClass X Y) (d w : ℕ)
    (hLocal : ∀ E : Finset (X × Y), ∃ decode : List (X × Y) → State → X → Finset Y,
      (∀ M s x, (decode M s x).card ≤ w) ∧
      ∀ S ⊆ E, Represents F S →
        ∃ M : List (X × Y), ∃ s : State, M.length ≤ d ∧ (∀ r ∈ M, r ∈ S) ∧
          ∀ r ∈ S, r.2 ∈ decode M s r.1) : Compressible F w := by
  classical
  letI : CompactSpace Bool := ⟨(Set.toFinite _).isCompact⟩
  let Sample := {S : Finset (X × Y) // Represents F S}
  let C : Set (Decisions X Y State) := boundedDecisions w
  have hc : IsCompact C := boundedDecisions_closed w |>.isCompact
  let T (S : Sample) := fitsSample (State := State) d S.val
  obtain ⟨D,hWidth,hAll⟩ := hc.inter_iInter_nonempty T (fun S => fitsSample_closed d S.val)
    (fun subs => by
      let E := subs.biUnion (fun S => S.val)
      obtain ⟨decode,hCard,hFit⟩ := hLocal E
      let D : Decisions X Y State := fun M s x y => decide (y ∈ decode M s x)
      refine ⟨D,?_,?_⟩
      · intro M s x L hL
        exact (Finset.card_le_card (fun y hy => by
          simpa only [D,decide_eq_true_eq] using hL y hy)).trans (hCard M s x)
      · apply Set.mem_iInter.mpr
        intro S
        apply Set.mem_iInter.mpr
        intro hs
        have hSE : S.val ⊆ E := fun r hr => Finset.mem_biUnion.mpr ⟨S,hs,hr⟩
        obtain ⟨M,s,hM,hSub,hFit⟩ := hFit S.val hSE S.property
        unfold T fitsSample
        apply Set.mem_iUnion.mpr
        refine ⟨⟨M,mem_shortLists hM hSub⟩,Set.mem_iUnion.mpr ⟨s,Set.mem_iInter.mpr (fun r => ?_)⟩⟩
        change decide (r.val.2 ∈ decode M s r.val.1) = true
        exact decide_eq_true (hFit _ r.property))
  have hf (M : List (X × Y)) (s : State) (x : X) : {y | D M s x y = true}.Finite := by
    by_contra! hn
    obtain ⟨L,hL,he⟩ := hn.exists_subset_card_eq (w+1)
    have hle := hWidth M s x L (fun y hy => hL hy)
    omega
  let Global (M : List (X × Y)) (s : State) (x : X) : Finset Y := (hf M s x).toFinset
  refine ⟨⟨d,State,inferInstance,Global,fun M s x => ?_,fun S hS => ?_⟩⟩
  · exact hWidth M s x _ (fun y hy => (Set.Finite.mem_toFinset (hf M s x)).mp hy)
  · have hSat : D ∈ fitsSample (State := State) d S := Set.mem_iInter.mp hAll (⟨S,hS⟩ : Sample)
    unfold fitsSample at hSat
    obtain ⟨M,hM⟩ := Set.mem_iUnion.mp hSat
    obtain ⟨s,hFit⟩ := Set.mem_iUnion.mp hM
    obtain ⟨hlen,hSub⟩ := shortLists_spec S d M.val M.property
    refine ⟨M.val,s,hlen,hSub,fun r hr => ?_⟩
    exact (Set.Finite.mem_toFinset _).mpr (Set.mem_iInter.mp hFit (⟨r,hr⟩ : ↥S))

end LeanPapers.DirectSums.Lists
