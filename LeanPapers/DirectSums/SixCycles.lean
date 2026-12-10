import LeanPapers.DirectSums.DS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-!
# The 108-concept counterexample

Section 6 uses three six-cycles on the pairs of labels in `{0,1,2}`.
The finite calculations below use the displayed cycles directly. We verify
the two lower-bound witnesses by checking all their deletion fibers and the
marginal upper bound by deleting rows with a missing direction.
-/

namespace LeanPapers.DirectSums.DS

theorem cube_one_iff {I V : Type*} {rows : Finset (I → V)} :
    Cube 1 rows ↔ rows.Nonempty ∧
      ∀ a ∈ rows, ∀ i, ∃ b ∈ rows, b ≠ a ∧ SameOff i b a := by
  classical
  constructor
  · intro h
    refine ⟨h.nonempty, ?_⟩
    intro a ha i
    obtain ⟨e, he, hrows⟩ := h.fiber a ha i
    by_cases he₀ : e 0 = a
    · refine ⟨e 1, (hrows 1).1, ?_, (hrows 1).2⟩
      intro he₁
      have h01 := he (he₀.trans he₁.symm)
      exact (by decide : (0 : Fin 2) ≠ 1) h01
    · exact ⟨e 0, (hrows 0).1, he₀, (hrows 0).2⟩
  · rintro ⟨hn, hw⟩
    refine ⟨hn, ?_⟩
    intro a ha i
    obtain ⟨b, hb, hba, hsame⟩ := hw a ha i
    let e : Fin 2 → (I → V) := ![a, b]
    refine ⟨e, ?_, ?_⟩
    · intro u v he
      fin_cases u <;> fin_cases v <;> simp_all [e]
    · intro t
      fin_cases t
      · exact ⟨ha, fun _ _ => rfl⟩
      · exact ⟨hb, hsame⟩

namespace SixCycles

/-- The first coordinate is the tag. Coordinates one through four use ordinary labels. -/
abbrev Input := Fin 5

/-- The first six table entries enumerate the unordered two-element supports. -/
def support : Fin 6 → Fin 2 → Input :=
  ![![1, 2], ![1, 3], ![1, 4], ![2, 3], ![2, 4], ![3, 4]]

/-- The three six-cycles, in the order printed in the paper. -/
def edges : Fin 3 → Fin 6 → ℕ × ℕ :=
  ![![(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)],
    ![(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 2)],
    ![(0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)]]

abbrev ConceptIndex := Fin 6 × Fin 3 × Fin 6

/-- Tag labels start at three. The tag encodes the support and cycle. -/
def word (a : ConceptIndex) (i : Input) : ℕ :=
  if i = 0 then 3 + a.1.val * 3 + a.2.1.val
  else if i = support a.1 0 then (edges a.2.1 a.2.2).1
  else if i = support a.1 1 then (edges a.2.1 a.2.2).2
  else 0

def concepts : Finset (Input → ℕ) := Finset.univ.image word

def conceptClass : Set (Input → ℕ) := ↑concepts

/-- An explicit decidable predicate for a second row in a deletion fiber. -/
def hasNeighbor {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (rows : Finset (I → V)) (a : I → V) (i : I) : Prop :=
  ∃ b ∈ rows, b ≠ a ∧ ∀ j, j ≠ i → b j = a j

instance {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (rows : Finset (I → V)) (a : I → V) (i : I) :
    Decidable (hasNeighbor rows a i) := by
  unfold hasNeighbor
  infer_instance

def retain {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (rows : Finset (I → V)) : Finset (I → V) :=
  rows.filter (fun a => ∀ i, hasNeighbor rows a i)

def peel {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (rows : Finset (I → V)) : ℕ → Finset (I → V)
  | 0 => rows
  | n + 1 => retain (peel rows n)

theorem Cube.subset_retain {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    {rows carrier : Finset (I → V)} (h : Cube 1 rows) (hsub : rows ⊆ carrier) :
    rows ⊆ retain carrier := by
  intro a ha
  refine Finset.mem_filter.mpr ⟨hsub ha, ?_⟩
  intro i
  obtain ⟨b, hb, hba, hsame⟩ := (cube_one_iff.mp h).2 a ha i
  exact ⟨b, hsub hb, hba, hsame⟩

theorem Cube.subset_peel {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    {rows carrier : Finset (I → V)} (h : Cube 1 rows) (hsub : rows ⊆ carrier) (steps : ℕ) :
    rows ⊆ peel carrier steps := by
  induction steps with
  | zero => exact hsub
  | succ steps ih => exact Cube.subset_retain h ih

theorem cube_of_retain_eq {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    {rows : Finset (I → V)} (hne : rows.Nonempty) (h : retain rows = rows) :
    Cube 1 rows := by
  refine cube_one_iff.mpr ⟨hne, ?_⟩
  intro a ha i
  have har : a ∈ retain rows := by rwa [h]
  exact (Finset.mem_filter.mp har).2 i

theorem card_concepts : concepts.card = 108 := by native_decide

def pairInput : Fin 2 → Input := ![1, 2]

def pairRows : Finset (Fin 2 → ℕ) :=
  (Finset.univ : Finset (Fin 6)).image (fun t i =>
    if i = 0 then (edges 0 t).1 else (edges 0 t).2)

theorem pairRows_nonempty : pairRows.Nonempty := by native_decide

theorem pairRows_fixed : retain pairRows = pairRows := by native_decide

theorem pairRows_subset : pairRows ⊆ concepts.image (fun f => f ∘ pairInput) := by
  native_decide

theorem marginal_two : HasDim conceptClass 1 2 := by
  refine ⟨⟨pairInput, by decide⟩, pairRows, cube_of_retain_eq pairRows_nonempty pairRows_fixed, ?_⟩
  intro a ha
  obtain ⟨f, hf, hfa⟩ := Finset.mem_image.mp (pairRows_subset ha)
  exact ⟨f, hf, fun i => congrFun hfa.symm i⟩

def tripleRows (x : Fin 3 → Input) : Finset (Fin 3 → ℕ) :=
  concepts.image (fun f => f ∘ x)

/-- The full three-coordinate trace has empty ordinary pseudocube core. -/
theorem triples_peel_empty :
    ∀ x : Fin 3 → Input, Function.Injective x → peel (tripleRows x) 8 = ∅ := by
  native_decide

theorem marginal_atMost_two : AtMost conceptClass 1 2 := by
  intro n h
  by_contra! hn
  obtain ⟨x, rows, hrows, hrep⟩ := h.lowerLength (show 3 ≤ n by omega)
  have hsub : rows ⊆ tripleRows x := by
    intro a ha
    obtain ⟨f, hf, hfa⟩ := hrep a ha
    exact Finset.mem_image.mpr ⟨f, hf, funext fun i => (hfa i).symm⟩
  have hs := Cube.subset_peel hrows hsub 8
  rw [triples_peel_empty x x.injective] at hs
  obtain ⟨a, ha⟩ := hrows.nonempty
  exact Finset.notMem_empty a (hs ha)

theorem marginal_exact : Exact conceptClass 1 2 := ⟨marginal_two, marginal_atMost_two⟩

/-- Index of the complementary two-element support. -/
def complement : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]

abbrev JointIndex := ConceptIndex × Fin 3 × Fin 6

def jointWord (a : JointIndex) (i : Input) : ℕ × ℕ :=
  (word a.1 i, word (complement a.1.1, a.2) i)

def jointRows : Finset (Input → ℕ × ℕ) :=
  Finset.univ.image jointWord

set_option maxRecDepth 8192 in
theorem jointRows_nonempty : jointRows.Nonempty := by
  unfold jointRows
  exact (show (Finset.univ : Finset JointIndex).Nonempty from
    ⟨((0, 0, 0), 0, 0), Finset.mem_univ _⟩).image jointWord

private def tagCandidates (a : JointIndex) : Finset JointIndex :=
  ((Finset.univ : Finset ConceptIndex).filter (fun b =>
    ∀ j : Input, j ≠ 0 → word b j = word a.1 j)).biUnion (fun b =>
      (Finset.univ : Finset (Fin 3 × Fin 6)).image (fun t => (b,t)))

private def ordinaryCandidates (a : JointIndex) : Finset JointIndex :=
  ((Finset.univ : Finset (Fin 6)).image (fun t => ((a.1.1, a.1.2.1, t), a.2))) ∪
    ((Finset.univ : Finset (Fin 6)).image (fun t => (a.1, a.2.1, t)))

private def jointCandidates (a : JointIndex) (i : Input) : Finset JointIndex :=
  if i = 0 then tagCandidates a else ordinaryCandidates a

private theorem joint_check : ∀ a : JointIndex, ∀ i : Input,
    ∃ b ∈ jointCandidates a i, jointWord b i ≠ jointWord a i ∧
      ∀ j : Input, j ≠ i → jointWord b j = jointWord a j := by
  native_decide

set_option maxRecDepth 8192 in
theorem joint_cube : Cube 1 jointRows := by
  refine cube_one_iff.mpr ⟨jointRows_nonempty, ?_⟩
  intro a ha i
  unfold jointRows at ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c, _, hne, hsame⟩ := joint_check b i
  refine ⟨jointWord c, ?_, fun h => hne (congrFun h i), hsame⟩
  unfold jointRows
  exact Finset.mem_image_of_mem jointWord (Finset.mem_univ c)

set_option maxRecDepth 8192 in
theorem square_five : HasDim (product conceptClass conceptClass) 1 5 := by
  refine ⟨⟨fun i => (i, i), fun _ _ hij => congrArg Prod.fst hij⟩,
    jointRows, joint_cube, ?_⟩
  intro a ha
  unfold jointRows at ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  let f := word b.1
  let g := word (complement b.1.1, b.2)
  have hf : f ∈ conceptClass := Finset.mem_image.mpr ⟨b.1, Finset.mem_univ _, rfl⟩
  have hg : g ∈ conceptClass := Finset.mem_image.mpr ⟨(complement b.1.1, b.2), Finset.mem_univ _, rfl⟩
  exact ⟨fun x => (f x.1, g x.2), ⟨f, hf, g, hg, rfl⟩, fun _ => rfl⟩

/-- Every edge of an ordinary witness has an endpoint unique to that edge. -/
theorem unique_projection {X Z Y V : Type*} {n : ℕ}
    {F : Set (X → Y)} {G : Set (Z → V)}
    {x : Fin n ↪ X × Z} {rows : Finset (Fin n → Y × V)} (hc : Cube 1 rows)
    (hrep : ∀ a ∈ rows, ∃ f ∈ product F G, ∀ j, a j = f (x j)) (i : Fin n) :
    (∀ j, (x j).1 = (x i).1 → j = i) ∨ (∀ j, (x j).2 = (x i).2 → j = i) := by
  by_contra! h
  obtain ⟨⟨j, hj, hji⟩, k, hk, hki⟩ := h
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨b, hb, hba, hab⟩ := (cube_one_iff.mp hc).2 a ha i
  obtain ⟨_, ⟨f, _, g, _, rfl⟩, hfa⟩ := hrep a ha
  obtain ⟨_, ⟨f', _, g', _, rfl⟩, hfb⟩ := hrep b hb
  apply hba
  apply eq_of_sameOff_of_eq hab
  apply Prod.ext
  · simpa [hfa, hfb, hj] using congrArg Prod.fst (hab j hji)
  · simpa [hfa, hfb, hk] using congrArg Prod.snd (hab k hki)


/-- If a first marginal row cannot change in specified directions, those directions
give a witness in the second factor. -/
theorem second_on_fixed_directions {X Z Y V : Type*} {n m q : ℕ} (hq : 1 ≤ q)
    {F : Set (X → Y)} {G : Set (Z → V)}
    {x : Fin n ↪ X × Z} {rows : Finset (Fin n → Y × V)} (hc : Cube q rows)
    (hrep : ∀ a ∈ rows, ∃ f ∈ product F G, ∀ j, a j = f (x j))
    {a₀ : Fin n → Y × V} (h₀ : a₀ ∈ rows) (s : Fin m ↪ Fin n)
    (hfix : ∀ a ∈ rows, ∀ b ∈ rows, (∀ j, (a j).1 = (a₀ j).1) →
      ∀ i, SameOff (s i) b a → (b (s i)).1 = (a (s i)).1) : HasDim G q m := by
  classical
  let held := rows.filter (fun a => ∀ j, (a j).1 = (a₀ j).1)
  let out (a : Fin n → Y × V) (i : Fin m) := (a (s i)).2
  have hheld : a₀ ∈ held := Finset.mem_filter.mpr ⟨h₀, fun _ => rfl⟩
  have fiber {a : Fin n → Y × V} (ha : a ∈ held) (i : Fin m) :
      ∃ e : Fin (q+1) → (Fin n → Y × V), Function.Injective e ∧
        ∀ t, e t ∈ held ∧ SameOff (s i) (e t) a := by
    obtain ⟨ha', hfirst⟩ := Finset.mem_filter.mp ha
    obtain ⟨e, he, her⟩ := hc.fiber a ha' (s i)
    refine ⟨e, he, fun t => ⟨Finset.mem_filter.mpr ⟨(her t).1, ?_⟩, (her t).2⟩⟩
    intro j
    by_cases hj : j = s i
    · subst j
      exact (hfix a ha' (e t) (her t).1 hfirst i (her t).2).trans (hfirst _)
    · exact (congrArg Prod.fst ((her t).2 j hj)).trans (hfirst j)
  have repr {a : Fin n → Y × V} (ha : a ∈ held) :
      ∃ g ∈ G, ∀ j, (a j).2 = g (x j).2 := by
    obtain ⟨_, ⟨_, _, g, hg, rfl⟩, ha'⟩ := hrep a (Finset.mem_filter.mp ha).1
    exact ⟨g, hg, fun j => congrArg Prod.snd (ha' j)⟩
  have moved {a b : Fin n → Y × V} (ha : a ∈ held) (hb : b ∈ held)
      (i : Fin m) (hab : SameOff (s i) a b) (hne : a ≠ b) :
      (a (s i)).2 ≠ (b (s i)).2 := by
    intro hsecond
    apply hne
    exact eq_of_sameOff_of_eq hab (Prod.ext
      (((Finset.mem_filter.mp ha).2 _).trans (((Finset.mem_filter.mp hb).2 _).symm)) hsecond)
  have hinj : Function.Injective (fun i => (x (s i)).2) := by
    intro i j hij
    by_contra hne
    obtain ⟨e, he, her⟩ := fiber hheld i
    let t₀ : Fin (q + 1) := 0
    let t₁ : Fin (q + 1) := ⟨1, by omega⟩
    have he₀₁ : e t₀ ≠ e t₁ := by
      intro heq
      have hval := congrArg Fin.val (he heq)
      simp [t₀, t₁] at hval
    have hsame : SameOff (s i) (e t₀) (e t₁) :=
      fun v hv => ((her t₀).2 v hv).trans (((her t₁).2 v hv).symm)
    have hmov := moved (her t₀).1 (her t₁).1 i hsame he₀₁
    obtain ⟨g₀, _, hg₀⟩ := repr (her t₀).1
    obtain ⟨g₁, _, hg₁⟩ := repr (her t₁).1
    apply hmov
    have hj := congrArg Prod.snd (hsame (s j) (fun h => hne (s.injective h).symm))
    simpa only [hg₀, hg₁, ← hij] using hj
  refine ⟨⟨fun i => (x (s i)).2, hinj⟩, held.image out,
    ⟨(show held.Nonempty from ⟨a₀, hheld⟩).image _, ?_⟩, ?_⟩
  · intro c hc' i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨e, he, her⟩ := fiber ha i
    refine ⟨out ∘ e, ?_, ?_⟩
    · intro u v huv
      by_contra hne
      have heuv : e u ≠ e v := fun h => hne (he h)
      exact moved (her u).1 (her v).1 i
        (fun j hj => ((her u).2 j hj).trans (((her v).2 j hj).symm)) heuv
        (congrFun huv i)
    · intro t
      exact ⟨Finset.mem_image.mpr ⟨e t, (her t).1, rfl⟩,
        fun j hj => congrArg Prod.snd ((her t).2 (s j) (fun h => hj (s.injective h)))⟩
  · intro c hc'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨g, hg, hga⟩ := repr ha
    exact ⟨g, hg, fun j => hga (s j)⟩

/-- Every indexed trace of the class has a row with at most three active directions. -/
def active {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (rows : Finset (I → V)) (a : I → V) : Finset I :=
  Finset.univ.filter (hasNeighbor rows a)

def peelDegree (rows : Finset (Input → ℕ)) : ℕ → Finset (Input → ℕ)
  | 0 => rows
  | n + 1 => (peelDegree rows n).filter (fun a => 4 ≤ (active (peelDegree rows n) a).card)

def mask (S : Finset Input) (f : Input → ℕ) (i : Input) : ℕ :=
  if i ∈ S then f i else 0

theorem masked_degree_certificate :
    ∀ S : Finset Input, peelDegree (concepts.image (mask S)) 8 = ∅ := by native_decide

theorem masked_low_degree {S : Finset Input} {rows : Finset (Input → ℕ)}
    (hne : rows.Nonempty) (hsub : rows ⊆ concepts.image (mask S)) :
    ∃ a ∈ rows, (active rows a).card ≤ 3 := by
  by_contra! hn
  have hh (n : ℕ) : rows ⊆ peelDegree (concepts.image (mask S)) n := by
    induction n with
    | zero => exact hsub
    | succ n ih =>
      intro a ha
      refine Finset.mem_filter.mpr ⟨ih ha, ?_⟩
      have amono : active rows a ⊆ active (peelDegree (concepts.image (mask S)) n) a := by
        intro i hi
        obtain ⟨b, hb, hba, hsame⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, ih hb, hba, hsame⟩
      have := Finset.card_le_card amono
      have := hn a ha
      omega
  obtain ⟨a, ha⟩ := hne
  have := hh 8 ha
  rw [masked_degree_certificate S] at this
  exact Finset.notMem_empty a this

theorem square_atMost_five : AtMost (product conceptClass conceptClass) 1 5 := by
  classical
  intro n hn
  obtain ⟨x, rows, hc, hrep⟩ := hn
  let S : Finset Input := Finset.univ.image (fun i : Fin n => (x i).1)
  have hinS (i : Fin n) : (x i).1 ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let rep (a : Fin n → ℕ × ℕ) (ha : a ∈ rows) :
      ∃ f ∈ conceptClass, ∀ i, (a i).1 = f (x i).1 := by
    obtain ⟨_, ⟨f, hf, _, _, rfl⟩, ha'⟩ := hrep a ha
    exact ⟨f, hf, fun i => congrArg Prod.fst (ha' i)⟩
  let f (a : {a // a ∈ rows}) := Classical.choose (rep a.1 a.2)
  have hfs (a : {a // a ∈ rows}) : f a ∈ conceptClass ∧ ∀ i, (a.1 i).1 = f a (x i).1 :=
    Classical.choose_spec (rep a.1 a.2)
  let Q := rows.attach.image (fun a => mask S (f a))
  have hQ : Q.Nonempty := hc.nonempty.attach.image _
  have hsub : Q ⊆ concepts.image (mask S) := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨f a, (hfs a).1, rfl⟩
  obtain ⟨c, hcQ, hl⟩ := masked_low_degree hQ hsub
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hcQ
  let bad : Finset (Fin n) := Finset.univ.filter (fun i =>
    ∃ a ∈ rows, ∃ b ∈ rows, (∀ j, (a j).1 = (a₀.1 j).1) ∧
      SameOff i b a ∧ (b i).1 ≠ (a i).1)
  have badproperties (i : Fin n) (hi : i ∈ bad) :
      (x i).1 ∈ active Q (mask S (f a₀)) ∧
        ∀ j, (x j).1 = (x i).1 → j = i := by
    obtain ⟨_, a, ha, b, hb, ha₀, hba, hne⟩ := Finset.mem_filter.mp hi
    have hz : ∀ j, (x j).1 = (x i).1 → j = i := by
      intro j hj
      by_contra hji
      apply hne
      have heq := congrArg Prod.fst (hba j hji)
      rw [(hfs ⟨b, hb⟩).2 j, (hfs ⟨a, ha⟩).2 j, hj,
        ← (hfs ⟨b, hb⟩).2 i, ← (hfs ⟨a, ha⟩).2 i] at heq
      exact heq
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
    refine ⟨mask S (f ⟨b, hb⟩), Finset.mem_image.mpr ⟨⟨b, hb⟩,
      Finset.mem_attach _ _, rfl⟩, ?_, ?_⟩
    · intro heq
      have hval := congrFun heq (x i).1
      rw [mask, mask, if_pos (hinS i), if_pos (hinS i),
        ← (hfs ⟨b, hb⟩).2 i, ← (hfs a₀).2 i, ← ha₀ i] at hval
      exact hne hval
    · intro j hj
      by_cases hjS : j ∈ S
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjS
        have hki : k ≠ i := fun h => hj (congrArg (fun t => (x t).1) h)
        rw [mask, mask, if_pos (hinS k), if_pos (hinS k),
          ← (hfs ⟨b, hb⟩).2 k, ← (hfs a₀).2 k, ← ha₀ k]
        exact congrArg Prod.fst (hba k hki)
      · simp [mask, hjS]
  have hbadcard : bad.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (fun i => (x i).1)
      (fun i hi => (badproperties i hi).1)
      (fun i hi j _ heq => ((badproperties i hi).2 j heq.symm).symm)).trans hl
  let good := Finset.univ \ bad
  let indexGood : ↥good ≃ Fin good.card := Fintype.equivFinOfCardEq (Fintype.card_coe good)
  let s : Fin good.card ↪ Fin n := indexGood.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : Fin good.card) : s i ∉ bad :=
    (Finset.mem_sdiff.mp (indexGood.symm i).2).2
  have hout : HasDim conceptClass 1 good.card := second_on_fixed_directions (by decide) hc hrep a₀.2
    s (by
      intro a ha b hb ha₀ i hi
      by_contra hne
      exact hs i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, b, hb, ha₀, hi, hne⟩))
  have hgood := marginal_atMost_two _ hout
  have hcard : good.card = n - bad.card := by
    simp [good, Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
  omega

theorem square_exact : Exact (product conceptClass conceptClass) 1 5 := ⟨square_five, square_atMost_five⟩

end SixCycles

end LeanPapers.DirectSums.DS
