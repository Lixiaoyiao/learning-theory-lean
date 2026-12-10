import LeanPapers.DirectSums.ListPACCharacterization
import LeanPapers.DirectSums.LocalCoverPower
import Mathlib.Algebra.BigOperators.Fin

/-! Exact PAC list tensorization for finite heterogeneous products. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {L : Type z}

private theorem pacListWidth_congr {F : PartialClass X Y} {G : PartialClass Z L}
    (h : ∀ k, PACListLearnable F k ↔ PACListLearnable G k) :
    pacListWidth F = pacListWidth G := by
  classical
  have he : PACListLearnable F = PACListLearnable G := funext fun k => propext (h k)
  let width (P : ℕ → Prop) : ℕ∞ :=
    if h : ∃ k, 0 < k ∧ P k then (Nat.find h : ℕ) else ⊤
  exact congrArg width he

private theorem pacListLearnable_pullback {F : PartialClass X Y} {G : PartialClass Z L}
    {k : ℕ} (h : PACListLearnable G k) (e : X → Z) (b : Y ≃ L)
    (hConcept : ∀ f ∈ F, ∃ g ∈ G, ∀ x y, f x = some y → g (e x) = some (b y)) :
    PACListLearnable F k :=
  pacListLearnable_iff_expected.mpr ((pacListLearnable_iff_expected.mp h).pullback
    e b b.symm b.symm_apply_apply hConcept)

private noncomputable def joinedOptions {r : ℕ} {A : Fin r → Type u}
    (p : ∀ i, Option (A i)) : Option (∀ i, A i) := by
  classical
  exact if hs : ∀ i, (p i).isSome then some (fun i => (p i).get (hs i)) else none

private theorem joinedOptions_eq_some {r : ℕ} {A : Fin r → Type u}
    {p : ∀ i, Option (A i)} {a : ∀ i, A i} :
    joinedOptions p = some a ↔ ∀ i, p i = some (a i) := by
  classical
  unfold joinedOptions
  split
  · rename_i hp
    constructor
    · intro h i
      have hi := congrFun (Option.some.inj h) i
      exact (Option.some_get (hp i)).symm.trans (congrArg some hi)
    · intro h
      apply congrArg some
      funext i
      exact Option.some.inj ((Option.some_get (hp i)).trans (h i))
  · rename_i hp
    constructor
    · simp
    · intro h
      exact False.elim (hp (fun i => by rw [h i]; rfl))

/-- Independent product of finitely many partial classes with heterogeneous
domains and label types. -/
noncomputable def familyProduct {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}
    (F : ∀ i, PartialClass (A i) (B i)) : PartialClass (∀ i, A i) (∀ i, B i) :=
  {h | ∃ f : ∀ i, A i → Option (B i), (∀ i, f i ∈ F i) ∧
    h = fun x => joinedOptions (fun i => f i (x i)) }

theorem nondegenerate_familyProduct {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}
    {F : ∀ i, PartialClass (A i) (B i)} (hF : ∀ i, Nondegenerate (F i)) :
    Nondegenerate (familyProduct F) := by
  classical
  choose f hf x y hy using hF
  refine ⟨fun a => joinedOptions (fun i => f i (a i)),⟨f,hf,rfl⟩,x,y,?_⟩
  exact joinedOptions_eq_some.mpr hy

private def headTail {r : ℕ} (A : Fin (r+1) → Type*) :
    (∀ i, A i) ≃ A 0 × (∀ j : Fin r, A j.succ) where
  toFun x := (x 0,fun j => x j.succ)
  invFun t := Fin.cons t.1 t.2
  left_inv x := funext fun i => Fin.cases (by simp) (fun _ => by simp) i
  right_inv := by rintro ⟨a,b⟩; simp

private theorem pairLabels_eq_some {a : Option X} {b : Option Y} {p : X × Y} :
    pairLabels a b = some p → a = some p.1 ∧ b = some p.2 := by
  rcases p with ⟨x,y⟩
  cases a <;> cases b <;> simp [pairLabels]

private theorem pacListWidth_familyProduct_succ {r : ℕ}
    {A : Fin (r+1) → Type u} {B : Fin (r+1) → Type v}
    (F : ∀ i, PartialClass (A i) (B i)) :
    pacListWidth (familyProduct F) =
      pacListWidth (Lists.product (F 0) (familyProduct (fun i : Fin r => F i.succ))) := by
  let L := familyProduct (fun i : Fin r => F i.succ)
  apply pacListWidth_congr
  intro k
  constructor
  · intro h
    refine pacListLearnable_pullback h (headTail A).symm (headTail B).symm ?_
    intro g hg
    obtain ⟨f0,hf0,g',hg',rfl⟩ := hg
    obtain ⟨fs,hfs,rfl⟩ := hg'
    let ff : ∀ i, A i → Option (B i) := Fin.cons f0 fs
    have hff : ∀ i, ff i ∈ F i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [ff] using hf0
      · simpa [ff] using hfs j
    refine ⟨fun x => joinedOptions (fun i => ff i (x i)),⟨ff,hff,rfl⟩,?_⟩
    intro x y hy
    have hs := pairLabels_eq_some hy
    refine joinedOptions_eq_some.mpr ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ff,headTail] using hs.1
    · simpa [ff,headTail] using joinedOptions_eq_some.mp hs.2 j
  · intro h
    refine pacListLearnable_pullback h (headTail A) (headTail B) ?_
    intro f hf
    obtain ⟨g,hg,rfl⟩ := hf
    let gTail (x : ∀ j : Fin r, A j.succ) := joinedOptions (fun j => g j.succ (x j))
    have hTail : gTail ∈ L := ⟨fun j => g j.succ,fun j => hg j.succ,rfl⟩
    refine ⟨fun x => pairLabels (g 0 x.1) (gTail x.2),⟨g 0,hg 0,gTail,hTail,rfl⟩,?_⟩
    intro x y hy
    have hxy := joinedOptions_eq_some.mp hy
    have ht : gTail (fun j : Fin r => x j.succ) = some (fun j : Fin r => y j.succ) :=
      joinedOptions_eq_some.mpr (fun j => hxy j.succ)
    change pairLabels (g 0 (x 0)) (gTail (fun j : Fin r => x j.succ)) =
      some (y 0,fun j : Fin r => y j.succ)
    simp [pairLabels,hxy 0,ht]

private theorem width_one_of_subsingleton_labels {F : PartialClass X Y}
    [Nonempty Y] [Subsingleton Y] : pacListWidth F = 1 := by
  have h : ExpectedListLearnable F 1 := by
    classical
    intro ε _
    let y : Y := Classical.choice ‹Nonempty Y›
    refine ⟨0,fun _ _ => ⟨fun _ _ => {y},fun _ _ => by simp,?_⟩⟩
    intro p _
    unfold expectedListError
    have hzero (z : List (X × Y) × (X × Y)) :
        predictionError (fun _ _ => {y}) z = 0 := by
      simp [predictionError,Subsingleton.elim z.2.2 y]
    rw [funext hzero,expectation_const]
    exact zero_le _
  exact pacListWidth_eq_of_exact ⟨by decide,pacListLearnable_iff_expected.mpr h,by omega⟩

/-- Exact tensorization for every finite family of nondegenerate factors,
with heterogeneous domains, partial concepts, and infinite widths allowed. -/
theorem pacListWidth_familyProduct {r : ℕ} {A : Fin r → Type u} {B : Fin r → Type v}
    (F : ∀ i, PartialClass (A i) (B i)) (hn : ∀ i, Nondegenerate (F i)) :
    pacListWidth (familyProduct F) = ∏ i, pacListWidth (F i) := by
  induction r with
  | zero =>
    letI : Nonempty (∀ i : Fin 0, B i) := ⟨fun i => Fin.elim0 i⟩
    letI : Subsingleton (∀ i : Fin 0, B i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    rw [width_one_of_subsingleton_labels,Fin.prod_univ_zero]
  | succ r ih =>
    rw [pacListWidth_familyProduct_succ,
      pacListWidth_product (hn 0) (nondegenerate_familyProduct (fun i => hn i.succ)),
      ih (fun i => F i.succ) (fun i => hn i.succ),Fin.prod_univ_succ]

/-- The exact power law for the recursively nested powers already used by
the compression and local-cover statements. -/
theorem pacListWidth_power {F : PartialClass X Y} (hF : Nondegenerate F) (r : ℕ) :
    pacListWidth (powerClass F r) = pacListWidth F^(r+1) := by
  induction r with
  | zero =>
    change pacListWidth F = pacListWidth F ^ 1
    rw [pow_one]
  | succ r ih =>
    change pacListWidth (Lists.product (powerClass F r) F) = _
    rw [pacListWidth_product (hF.powerClass r) hF,ih,pow_succ (pacListWidth F) (r+1)]

end LeanPapers.DirectSums.Lists
