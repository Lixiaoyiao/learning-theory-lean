import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Constant-record compression and local list covers

A partial concept returns `none` where it is undefined. A message is an
ordered list of actual training records and an auxiliary state in a fixed
finite type. The decoder sees the message and the query alone.
-/

namespace LeanPapers.DirectSums.Lists

universe u v w z

abbrev PartialClass (X : Type u) (Y : Type v) := Set (X → Option Y)

variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

def pairLabels : Option Y → Option V → Option (Y × V)
  | some y, some v => some (y, v)
  | _, _ => none

def product (F : PartialClass X Y) (G : PartialClass Z V) :
    PartialClass (X × Z) (Y × V) :=
  {h | ∃ f ∈ F, ∃ g ∈ G, h = fun x : X × Z => pairLabels (f x.1) (g x.2)}

def Represents (H : PartialClass X Y) (S : Finset (X × Y)) : Prop :=
  ∃ f ∈ H, ∀ r ∈ S, f r.1 = some r.2

structure Scheme (H : PartialClass X Y) (w : ℕ) where
  budget : ℕ
  State : Type
  finiteState : Finite State
  decode : List (X × Y) → State → X → Finset Y
  card_decode : ∀ M s x, (decode M s x).card ≤ w
  consistent : ∀ S, Represents H S →
    ∃ M : List (X × Y), ∃ s : State,
      M.length ≤ budget ∧ (∀ r ∈ M, r ∈ S) ∧ (∀ r ∈ S, r.2 ∈ decode M s r.1)

def Compressible (H : PartialClass X Y) (w : ℕ) : Prop :=
  Nonempty (Scheme H w)

def ExactCompression (H : PartialClass X Y) (w : ℕ) : Prop :=
  0 < w ∧ Compressible H w ∧ ∀ v, 0 < v → Compressible H v → w ≤ v

private def fstRecord (r : (X × Z) × (Y × V)) : X × Y := (r.1.1, r.2.1)
private def sndRecord (r : (X × Z) × (Y × V)) : Z × V := (r.1.2, r.2.2)

/-- Lift projected message records to actual records from the original sample. -/
theorem liftRecords {A B : Type*} (f : A → B) (S : Finset A) [DecidableEq B]
    (L : List B) (h : ∀ r ∈ L, r ∈ S.image f) :
    ∃ M : List A, M.map f = L ∧ M.length = L.length ∧ (∀ r ∈ M, r ∈ S) := by
  induction L with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a L ih =>
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h a (by simp))
    obtain ⟨M, hM, hlen, hsub⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨b :: M, by simp [hba, hM], by simp [hlen], ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hb
    · exact hsub r hr

private theorem restrictRepresented (F : PartialClass X Y) (G : PartialClass Z V)
    (S : Finset ((X × Z) × (Y × V)))
    [DecidableEq (X × Y)] [DecidableEq (Z × V)]
    (hS : Represents (product F G) S) :
    Represents F (S.image fstRecord) ∧ Represents G (S.image sndRecord) := by
  obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hfit⟩ := hS
  have halves (r : (X × Z) × (Y × V)) (hr : r ∈ S) :
      f r.1.1 = some r.2.1 ∧ g r.1.2 = some r.2.2 := by
    have h := hfit r hr
    cases ha : f r.1.1 <;> cases hb : g r.1.2 <;> simp_all [pairLabels]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  constructor
  · refine ⟨f, hf, ?_⟩
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    exact (halves s hs).1
  · refine ⟨g, hg, ?_⟩
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    exact (halves s hs).2

/-- Concatenating lifted marginal messages gives a product scheme of width `a * b`. -/
noncomputable def Scheme.product {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (p : Scheme F a) (q : Scheme G b) : Scheme (product F G) (a * b) := by
  classical
  haveI := p.finiteState
  haveI := q.finiteState
  refine
    { budget := p.budget + q.budget
      State := p.State × q.State × Fin (p.budget + 1)
      finiteState := inferInstance
      decode := fun M s x =>
        (p.decode ((M.take s.2.2.val).map fstRecord) s.1 x.1) ×ˢ
          (q.decode ((M.drop s.2.2.val).map sndRecord) s.2.1 x.2)
      card_decode := ?_
      consistent := ?_ }
  · intro M s x
    rw [Finset.card_product]
    exact Nat.mul_le_mul (p.card_decode _ _ _) (q.card_decode _ _ _)
  · intro S hS
    obtain ⟨hF, hG⟩ := restrictRepresented F G S hS
    obtain ⟨L, s, hL, hLsub, hFfit⟩ := p.consistent _ hF
    obtain ⟨R, t, hR, hRsub, hGfit⟩ := q.consistent _ hG
    obtain ⟨M, hmapM, hM, hMsub⟩ := liftRecords fstRecord S L hLsub
    obtain ⟨N, hmapN, hN, hNsub⟩ := liftRecords sndRecord S R hRsub
    refine ⟨M ++ N, (s, t, ⟨L.length, by omega⟩), by simp [hM, hN]; omega, ?_, ?_⟩
    · intro r hr
      exact (List.mem_append.mp hr).elim (hMsub r) (hNsub r)
    · intro r hr
      apply Finset.mem_product.mpr
      simp only [← hM, List.take_left, List.drop_left, hmapM, hmapN]
      exact ⟨hFfit _ (Finset.mem_image_of_mem _ hr), hGfit _ (Finset.mem_image_of_mem _ hr)⟩

theorem compressible_product {F : PartialClass X Y} {G : PartialClass Z V}
    {a b : ℕ} (hF : Compressible F a) (hG : Compressible G b) :
    Compressible (product F G) (a * b) := by
  obtain ⟨f⟩ := hF
  obtain ⟨g⟩ := hG
  exact ⟨f.product g⟩

/-- Constraining the second input to one defined record lets a decoder compress
the entire first class at the same width. -/
noncomputable def Scheme.projectLeft {F : PartialClass X Y} {G : PartialClass Z V}
    {w : ℕ} {g : Z → Option V} (hg : g ∈ G) {z₀ : Z} {v₀ : V}
    (hv : g z₀ = some v₀) (p : Scheme (Lists.product F G) w) : Scheme F w := by
  classical
  let lift (r : X × Y) : (X × Z) × (Y × V) := ((r.1, z₀), (r.2, v₀))
  refine
    { budget := p.budget
      State := p.State
      finiteState := p.finiteState
      decode := fun M s x => (p.decode (M.map lift) s (x, z₀)).image Prod.fst
      card_decode := fun M s x => (Finset.card_image_le).trans (p.card_decode _ _ _)
      consistent := ?_ }
  intro S hS
  have hprod : Represents (Lists.product F G) (S.image lift) := by
    obtain ⟨f, hf, hfit⟩ := hS
    refine ⟨_, ⟨f, hf, g, hg, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    simp [lift, pairLabels, hfit a ha, hv]
  obtain ⟨M, s, hM, hMsub, hfit⟩ := p.consistent _ hprod
  have hlift (r : (X × Z) × (Y × V)) (hr : r ∈ M) :
      fstRecord r ∈ S ∧ lift (fstRecord r) = r := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hMsub r hr)
    exact ⟨ha, rfl⟩
  have hmap : (M.map fstRecord).map lift = M := by
    rw [List.map_map]
    nth_rw 2 [← List.map_id M]
    apply List.map_congr_left
    exact fun r hr => (hlift r hr).2
  refine ⟨M.map fstRecord, s, by simpa using hM, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact (hlift r hr).1
  · intro a ha
    rw [hmap]
    exact Finset.mem_image.mpr ⟨(a.2, v₀), hfit _ (Finset.mem_image_of_mem _ ha), rfl⟩

theorem compressible_projectLeft {F : PartialClass X Y} {G : PartialClass Z V}
    {w : ℕ} {g : Z → Option V} (hg : g ∈ G) {z₀ : Z} {v₀ : V}
    (hv : g z₀ = some v₀) (h : Compressible (product F G) w) : Compressible F w :=
  h.elim (fun p => ⟨p.projectLeft hg hv⟩)

/-- A width-bounded local cover on the specified unlabeled support. -/
def LocalCover (H : PartialClass X Y) (S : Finset X) (width count : ℕ) : Prop :=
  ∃ tables : Finset (X → Finset Y), tables.card ≤ count ∧
    (∀ L ∈ tables, ∀ x ∈ S, (L x).card ≤ width) ∧
    ∀ f ∈ H, ∃ L ∈ tables, ∀ x ∈ S, ∀ y, f x = some y → y ∈ L x

def PolynomialCover (H : PartialClass X Y) (width : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ S : Finset X, LocalCover H S width (c * (S.card + 1) ^ d)

def ExactPolynomialCover (H : PartialClass X Y) (w : ℕ) : Prop :=
  0 < w ∧ PolynomialCover H w ∧ ∀ v, 0 < v → PolynomialCover H v → w ≤ v

/-- The diagonal class of a binary partial product, recording the first bit. -/
def parityClass (F : PartialClass X Bool) (G : PartialClass Z Bool) (e : Bool) :
    PartialClass (X × Z) Bool :=
  {h | ∃ f ∈ F, ∃ g ∈ G, h = fun x => do
    let a ← f x.1
    let b ← g x.2
    if Bool.xor a b = e then some a else none}


open scoped BigOperators

private noncomputable def partners (menu : Finset (Y × V)) (v : V) : Finset Y := by
  classical
  exact (menu.filter (fun p => p.2 = v)).image Prod.fst

private noncomputable def heavy (i : ℕ) (menu : Finset (Y × V)) : Finset V := by
  classical
  exact (menu.image Prod.snd).filter (fun v => i ≤ (partners menu v).card)

private theorem partners_mem {menu : Finset (Y × V)} {y : Y} {v : V}
    (hm : (y, v) ∈ menu) : y ∈ partners menu v := by
  classical
  exact Finset.mem_image.mpr ⟨(y, v), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩

private theorem partners_small {i : ℕ} (hi : 0 < i) {menu : Finset (Y × V)} {v : V}
    (hv : v ∉ heavy i menu) : (partners menu v).card ≤ i - 1 := by
  classical
  by_contra contra
  have hc : i ≤ (partners menu v).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (hi.trans_le hc)
  obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hy
  obtain ⟨hpm, hpv⟩ := Finset.mem_filter.mp hp
  apply hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpm, hpv⟩, hc⟩

private theorem heavy_small {i j : ℕ} {menu : Finset (Y × V)}
    (h : menu.card < i * j) : (heavy i menu).card ≤ j - 1 := by
  classical
  have hc : i * (heavy i menu).card ≤ menu.card := calc
    i * (heavy i menu).card = ∑ _v ∈ heavy i menu, i := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ heavy i menu, (menu.filter (fun p => p.2 = v)).card := by
      apply Finset.sum_le_sum
      intro v hv
      exact (Finset.mem_filter.mp hv).2.trans Finset.card_image_le
    _ = (menu.filter (fun p => p.2 ∈ heavy i menu)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ Prod.snd
    _ ≤ menu.card := Finset.card_filter_le _ _
  by_contra contra
  have hj : j ≤ (heavy i menu).card := by omega
  exact (not_le_of_gt h) ((Nat.mul_le_mul_left i hj).trans hc)

/-- Finite-grid cover extraction (Lemma C.3). -/
theorem finite_grid {F : PartialClass X Y} {G : PartialClass Z V}
    {U : Finset X} {S : Finset Z} {w count i j : ℕ}
    (hw : w < i * j) (hcover : LocalCover (product F G) (U ×ˢ S) w count) :
    LocalCover F U (i - 1) count ∨ LocalCover G S (j - 1) (count * U.card) := by
  classical
  have hi : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    simp [this] at hw
  obtain ⟨tables, hcount, hwidth, hfit⟩ := hcover
  let rightMenu (L : (X × Z) → Finset (Y × V)) (x : X) (z : Z) := heavy i (L (x,z))
  let rightTables := (tables ×ˢ U).image (fun p => rightMenu p.1 p.2)
  by_cases rightCover :
      ∀ g ∈ G, ∃ T ∈ rightTables, ∀ z ∈ S, ∀ v, g z = some v → v ∈ T z
  · right
    refine ⟨rightTables, ?_, ?_, rightCover⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul_right _ hcount
    · intro T hT z hz
      obtain ⟨⟨L,x⟩, hLx, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hL, hx⟩ := Finset.mem_product.mp hLx
      exact heavy_small ((hwidth L hL (x,z) (Finset.mem_product.mpr ⟨hx,hz⟩)).trans_lt hw)
  · left
    push Not at rightCover
    obtain ⟨g, hg, hmiss⟩ := rightCover
    let probe (L : (X × Z) → Finset (Y × V)) (x : X) (p : Z × V) :=
      p.1 ∈ S ∧ g p.1 = some p.2 ∧ p.2 ∉ rightMenu L x p.1
    have hprobe (L) (hL : L ∈ tables) (x) (hx : x ∈ U) : ∃ p, probe L x p := by
      obtain ⟨z, hz, v, hgz, hv⟩ := hmiss (rightMenu L x)
        (Finset.mem_image.mpr ⟨(L,x), Finset.mem_product.mpr ⟨hL,hx⟩, rfl⟩)
      exact ⟨(z,v), hz, hgz, hv⟩
    let leftMenu (L : (X × Z) → Finset (Y × V)) (x : X) : Finset Y :=
      if h : ∃ p, probe L x p then
        partners (L (x, (Classical.choose h).1)) (Classical.choose h).2
      else ∅
    refine ⟨tables.image leftMenu, Finset.card_image_le.trans hcount, ?_, ?_⟩
    · intro T hT x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hT
      simp only [leftMenu, dif_pos (hprobe L hL x hx)]
      exact partners_small hi (Classical.choose_spec (hprobe L hL x hx)).2.2
    · intro f hf
      let pair (x : X × Z) := pairLabels (f x.1) (g x.2)
      have hpair : pair ∈ product F G := ⟨f, hf, g, hg, rfl⟩
      obtain ⟨L, hL, hLfit⟩ := hfit pair hpair
      refine ⟨leftMenu L, Finset.mem_image_of_mem _ hL, ?_⟩
      intro x hx y hfy
      simp only [leftMenu, dif_pos (hprobe L hL x hx)]
      let p := Classical.choose (hprobe L hL x hx)
      obtain ⟨hpS, hpg, _⟩ := Classical.choose_spec (hprobe L hL x hx)
      change g p.1 = some p.2 at hpg
      refine partners_mem (hLfit (x, p.1) (Finset.mem_product.mpr ⟨hx,hpS⟩) (y,p.2) ?_)
      simp [pair, pairLabels, hfy, hpg]


/-- Ordered messages of bounded length drawn from a finite record set. -/
def shortLists {A : Type*} [DecidableEq A] (S : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ shortLists S n).image (fun p => p.1 :: p.2))

theorem mem_shortLists {A : Type*} [DecidableEq A] {S : Finset A}
    {L : List A} {n : ℕ} (hlen : L.length ≤ n) (hsub : ∀ r ∈ L, r ∈ S) :
    L ∈ shortLists S n := by
  induction n generalizing L with
  | zero =>
    have hzero : L.length = 0 := by omega
    simp [shortLists, List.length_eq_zero_iff.mp hzero]
  | succ n ih =>
    cases L with
    | nil => simp [shortLists]
    | cons a L =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(a,L), Finset.mem_product.mpr ⟨hsub a (by simp),
        ih (by simpa using hlen) (fun b hb => hsub b (by simp [hb]))⟩, rfl⟩

theorem shortLists_length_le {A : Type*} [DecidableEq A] {S : Finset A}
    {L : List A} {n : ℕ} (h : L ∈ shortLists S n) : L.length ≤ n := by
  induction n generalizing L with
  | zero =>
    have he : L = [] := Finset.mem_singleton.mp h
    simp [he]
  | succ n ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · obtain ⟨⟨a,M⟩,hm,rfl⟩ := Finset.mem_image.mp h
      have hlen := ih (Finset.mem_product.mp hm).2
      simpa only [List.length_cons] using Nat.succ_le_succ hlen

theorem card_shortLists {A : Type*} [DecidableEq A] (S : Finset A) (n : ℕ) :
    (shortLists S n).card ≤ (S.card + 1) ^ n := by
  induction n with
  | zero => simp [shortLists]
  | succ n ih =>
    rw [pow_succ]
    calc
      (shortLists S (n+1)).card ≤ (S.card * (shortLists S n).card) + 1 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h := Finset.card_image_le (s := S ×ˢ shortLists S n)
          (f := fun p => p.1 :: p.2)
        rw [Finset.card_product] at h
        omega
      _ ≤ (S.card * (S.card + 1)^n) + (S.card + 1)^n := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))
      _ = (S.card + 1)^n * (S.card + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S.card]

/-- With a finite label alphabet, enumerating all messages on a support
gives polynomial-size local covers. -/
theorem Compressible.polynomialCover {F : PartialClass X Y} [Fintype Y] {w : ℕ}
    (h : Compressible F w) : PolynomialCover F w := by
  classical
  obtain ⟨p⟩ := h
  letI := p.finiteState
  letI := Fintype.ofFinite p.State
  refine ⟨(Fintype.card Y + 1) ^ p.budget * Fintype.card p.State, p.budget, ?_⟩
  intro S
  let allRecords := S ×ˢ (Finset.univ : Finset Y)
  let messages := (shortLists allRecords p.budget) ×ˢ (Finset.univ : Finset p.State)
  refine ⟨messages.image (fun m => p.decode m.1 m.2), ?_, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [show messages.card = (shortLists allRecords p.budget).card * Fintype.card p.State by
      simp only [messages, Finset.card_product, Finset.card_univ]]
    refine (Nat.mul_le_mul_right _ (card_shortLists _ _)).trans ?_
    have hbase : allRecords.card + 1 ≤ (Fintype.card Y + 1) * (S.card + 1) := by
      simp [allRecords, Nat.mul_add, Nat.mul_comm]
      omega
    calc
      (allRecords.card + 1)^p.budget * Fintype.card p.State
          ≤ ((Fintype.card Y + 1) * (S.card + 1))^p.budget * Fintype.card p.State :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
      _ = (Fintype.card Y + 1)^p.budget * Fintype.card p.State * (S.card + 1)^p.budget := by
        rw [Nat.mul_pow, Nat.mul_right_comm]
  · intro L hL x _
    obtain ⟨⟨M,s⟩, _, rfl⟩ := Finset.mem_image.mp hL
    exact p.card_decode M s x
  · intro f hf
    let S' := allRecords.filter (fun r => f r.1 = some r.2)
    obtain ⟨M, s, hM, hMsub, hfit⟩ := p.consistent S'
      ⟨f, hf, fun r hr => (Finset.mem_filter.mp hr).2⟩
    refine ⟨p.decode M s, Finset.mem_image.mpr ⟨(M,s), Finset.mem_product.mpr
      ⟨mem_shortLists hM (fun r hr => (Finset.mem_filter.mp (hMsub r hr)).1),
        Finset.mem_univ _⟩, rfl⟩, ?_⟩
    intro x hx y hxy
    exact hfit (x,y) (Finset.mem_filter.mpr ⟨
      Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hxy⟩)


private theorem parity_data {F : PartialClass X Bool} {G : PartialClass Z Bool}
    {e : Bool} {h : (X × Z) → Option Bool} (hh : h ∈ parityClass F G e) :
    ∃ f ∈ F, ∃ g ∈ G, ∀ x b, h x = some b →
      f x.1 = some b ∧ g x.2 = some (Bool.xor b e) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hh
  refine ⟨f, hf, g, hg, ?_⟩
  intro ⟨x,z⟩ b hb
  cases hfx : f x with
  | none => simp [hfx] at hb
  | some a =>
    cases hgz : g z with
    | none => simp [hfx, hgz] at hb
    | some d =>
      cases a <;> cases d <;> cases e <;> cases b <;>
        simp_all [Bool.xor]

/-- The finite-grid part of the parity reduction. A width-three polynomial
cover of the product supplies a unary polynomial cover of either diagonal. -/
theorem parityCover_of_productCover {F : PartialClass X Bool} {G : PartialClass Z Bool}
    (e : Bool) (h : PolynomialCover (product F G) 3) :
    PolynomialCover (parityClass F G e) 1 := by
  classical
  obtain ⟨c, d, h⟩ := h
  refine ⟨c, 2*d + 1, ?_⟩
  intro S
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  let n := S.card
  let C := c * ((A ×ˢ B).card + 1)^d
  have hA : A.card ≤ n := Finset.card_image_le
  have hB : B.card ≤ n := Finset.card_image_le
  have hprod : (A ×ˢ B).card + 1 ≤ (n + 1)^2 := by
    rw [Finset.card_product]
    have hmul := Nat.mul_le_mul hA hB
    nlinarith
  have hcount : C * (n + 1) ≤ c * (n + 1) ^ (2 * d + 1) := by
    unfold C
    rw [pow_succ, pow_mul, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hprod _))
  have hleft : C ≤ c * (n + 1) ^ (2 * d + 1) := by
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans hcount
  have hright : C * A.card ≤ c * (n + 1) ^ (2 * d + 1) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hA)).trans hcount
  have hinA {x : X × Z} (hx : x ∈ S) : x.1 ∈ A := Finset.mem_image_of_mem _ hx
  have hinB {x : X × Z} (hx : x ∈ S) : x.2 ∈ B := Finset.mem_image_of_mem _ hx
  rcases finite_grid (i := 2) (j := 2) (by decide) (h (A ×ˢ B)) with p | q
  · obtain ⟨tables, htables, hwidth, hcover⟩ := p
    let lift (L : X → Finset Bool) (x : X × Z) := L x.1
    refine ⟨tables.image lift, Finset.card_image_le.trans (htables.trans hleft), ?_, ?_⟩
    · intro L hL x hx
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hL
      exact hwidth T hT x.1 (hinA hx)
    · intro f hf
      obtain ⟨a, ha, b, _, hb⟩ := parity_data hf
      obtain ⟨L, hL, hfit⟩ := hcover a ha
      exact ⟨lift L, Finset.mem_image_of_mem _ hL,
        fun x hx bit hxbit => hfit x.1 (hinA hx) bit (hb x bit hxbit).1⟩
  · obtain ⟨tables, htables, hwidth, hcover⟩ := q
    let lift (L : Z → Finset Bool) (x : X × Z) := (L x.2).image (fun b => Bool.xor b e)
    refine ⟨tables.image lift, Finset.card_image_le.trans (htables.trans hright), ?_, ?_⟩
    · intro L hL x hx
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hL
      exact Finset.card_image_le.trans (hwidth T hT x.2 (hinB hx))
    · intro f hf
      obtain ⟨a, _, b, hb, hfit'⟩ := parity_data hf
      obtain ⟨L, hL, hfit⟩ := hcover b hb
      refine ⟨lift L, Finset.mem_image_of_mem _ hL, ?_⟩
      intro x hx bit hxbit
      refine Finset.mem_image.mpr ⟨Bool.xor bit e,
        hfit x.2 (hinB hx) _ (hfit' x bit hxbit).2, ?_⟩
      cases bit <;> cases e <;> rfl

/-- The first implication of the parity reduction in Appendix C. -/
theorem parityCover_of_compression {F : PartialClass X Bool} {G : PartialClass Z Bool}
    (e : Bool) (h : Compressible (product F G) 3) :
    ExactPolynomialCover (parityClass F G e) 1 :=
  ⟨by decide, parityCover_of_productCover e h.polynomialCover, fun _ hp _ => hp⟩


private def diagonalRecord (r : (X × Z) × (Bool × Bool)) : (X × Z) × Bool := (r.1, r.2.1)

private theorem paritySecond (r : Bool × Bool) (e : Bool) (h : Bool.xor r.1 r.2 = e) :
    Bool.xor r.1 e = r.2 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> simp_all [Bool.xor]

/-- Decoding the two parity subsamples and taking the union of their
rehydrated lists gives a decoder for the full product. -/
noncomputable def Scheme.joinParities {F : PartialClass X Bool} {G : PartialClass Z Bool}
    {a b : ℕ} (p : Scheme (parityClass F G false) a)
    (q : Scheme (parityClass F G true) b) : Scheme (Lists.product F G) (a+b) := by
  classical
  letI := p.finiteState
  letI := q.finiteState
  let rehydrate (e bit : Bool) : Bool × Bool := (bit, Bool.xor bit e)
  refine
    { budget := p.budget + q.budget
      State := p.State × q.State × Fin (p.budget + 1)
      finiteState := inferInstance
      decode := fun M s x =>
        (p.decode ((M.take s.2.2.val).map diagonalRecord) s.1 x).image (rehydrate false) ∪
          (q.decode ((M.drop s.2.2.val).map diagonalRecord) s.2.1 x).image (rehydrate true)
      card_decode := ?_
      consistent := ?_ }
  · intro M s x
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (p.card_decode _ _ _))
      (Finset.card_image_le.trans (q.card_decode _ _ _)))
  · intro S hS
    let sub (e : Bool) := S.filter (fun r => Bool.xor r.2.1 r.2.2 = e)
    have hsub (e : Bool) : Represents (parityClass F G e) ((sub e).image diagonalRecord) := by
      obtain ⟨_, ⟨f,hf,g,hg,rfl⟩, hfit⟩ := hS
      refine ⟨_, ⟨f,hf,g,hg,rfl⟩, ?_⟩
      intro r hr
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨htS, htP⟩ := Finset.mem_filter.mp ht
      have h := hfit t htS
      change pairLabels (f t.1.1) (g t.1.2) = some t.2 at h
      have hleft : f t.1.1 = some t.2.1 := by
        cases hfx : f t.1.1 <;> cases hgz : g t.1.2 <;> simp [pairLabels, hfx, hgz] at h ⊢
        exact congrArg Prod.fst h
      have hright : g t.1.2 = some t.2.2 := by
        cases hfx : f t.1.1 <;> cases hgz : g t.1.2 <;> simp [pairLabels, hfx, hgz] at h ⊢
        exact congrArg Prod.snd h
      simp [diagonalRecord, hleft, hright, htP]
    obtain ⟨L,s,hL,hLmem,hLfit⟩ := p.consistent _ (hsub false)
    obtain ⟨R,t,hR,hRmem,hRfit⟩ := q.consistent _ (hsub true)
    obtain ⟨M,hmapM,hM,hMmem⟩ := liftRecords diagonalRecord _ L hLmem
    obtain ⟨N,hmapN,hN,hNmem⟩ := liftRecords diagonalRecord _ R hRmem
    refine ⟨M ++ N, (s,t,⟨L.length, by omega⟩), by simp [hM,hN]; omega, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact (Finset.mem_filter.mp (hMmem r h)).1
      · exact (Finset.mem_filter.mp (hNmem r h)).1
    · intro r hr
      simp only [← hM, List.take_left, List.drop_left, hmapM, hmapN, Finset.mem_union]
      cases he : Bool.xor r.2.1 r.2.2 with
      | false =>
        left
        have hmem := Finset.mem_image_of_mem diagonalRecord (Finset.mem_filter.mpr ⟨hr,he⟩ :
          r ∈ sub false)
        exact Finset.mem_image.mpr ⟨r.2.1, hLfit (diagonalRecord r) hmem,
          Prod.ext rfl (paritySecond r.2 false he)⟩
      | true =>
        right
        have hmem := Finset.mem_image_of_mem diagonalRecord (Finset.mem_filter.mpr ⟨hr,he⟩ :
          r ∈ sub true)
        exact Finset.mem_image.mpr ⟨r.2.1, hRfit (diagonalRecord r) hmem,
          Prod.ext rfl (paritySecond r.2 true he)⟩

/-- The second implication of the parity reduction in Appendix C. -/
theorem compression_of_unary_parities {F : PartialClass X Bool} {G : PartialClass Z Bool}
    (h₀ : Compressible (parityClass F G false) 1)
    (h₁ : Compressible (parityClass F G true) 1) :
    Compressible (product F G) 2 := by
  obtain ⟨p⟩ := h₀
  obtain ⟨q⟩ := h₁
  exact ⟨p.joinParities q⟩


private def swapRecord (r : (X × Z) × (Y × V)) : (Z × X) × (V × Y) :=
  (r.1.swap, r.2.swap)

private theorem swappedSample {F : PartialClass X Y} {G : PartialClass Z V}
    [DecidableEq ((Z × X) × (V × Y))] {S : Finset ((X × Z) × (Y × V))}
    (h : Represents (product F G) S) : Represents (product G F) (S.image swapRecord) := by
  obtain ⟨_,⟨f,hf,g,hg,rfl⟩,hfit⟩ := h
  refine ⟨_,⟨g,hg,f,hf,rfl⟩,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
  have h := hfit t ht
  change pairLabels (f t.1.1) (g t.1.2) = some t.2 at h
  change pairLabels (g t.1.2) (f t.1.1) = some t.2.swap
  cases hf' : f t.1.1 <;> cases hg' : g t.1.2 <;> simp [pairLabels,hf',hg'] at h ⊢
  exact congrArg Prod.swap h

noncomputable def Scheme.swapFactors {F : PartialClass X Y} {G : PartialClass Z V}
    {w : ℕ} (p : Scheme (Lists.product F G) w) : Scheme (Lists.product G F) w := by
  classical
  refine
    { budget := p.budget
      State := p.State
      finiteState := p.finiteState
      decode := fun M s x => (p.decode (M.map swapRecord) s x.swap).image Prod.swap
      card_decode := fun _ _ _ => Finset.card_image_le.trans (p.card_decode _ _ _)
      consistent := ?_ }
  intro S hS
  obtain ⟨M,s,hM,hMsub,hfit⟩ := p.consistent _ (swappedSample hS)
  obtain ⟨N,hN,hNlen,hNsub⟩ := liftRecords swapRecord S M hMsub
  refine ⟨N,s,hNlen.trans_le hM,hNsub,?_⟩
  intro r hr
  rw [hN]
  exact Finset.mem_image.mpr ⟨r.2.swap,
    hfit (swapRecord r) (Finset.mem_image_of_mem _ hr), rfl⟩

theorem compressible_projectRight {F : PartialClass X Y} {G : PartialClass Z V}
    {w : ℕ} {f : X → Option Y} (hf : f ∈ F) {x₀ : X} {y₀ : Y}
    (hy : f x₀ = some y₀) (h : Compressible (product F G) w) : Compressible G w :=
  h.elim (fun p => ⟨p.swapFactors.projectLeft hf hy⟩)

/-- The universal lower and upper bounds in the arbitrary-alphabet compression theorem. -/
theorem compression_bounds {F : PartialClass X Y} {G : PartialClass Z V}
    {a b c : ℕ} (hF : ExactCompression F a) (hG : ExactCompression G b)
    (hprod : ExactCompression (product F G) c)
    {f : X → Option Y} (hf : f ∈ F) {x₀ : X} {y₀ : Y} (hy : f x₀ = some y₀)
    {g : Z → Option V} (hg : g ∈ G) {z₀ : Z} {v₀ : V} (hv : g z₀ = some v₀) :
    max a b ≤ c ∧ c ≤ a * b :=
  ⟨max_le (hF.2.2 _ hprod.1 (compressible_projectLeft hg hv hprod.2.1))
      (hG.2.2 _ hprod.1 (compressible_projectRight hf hy hprod.2.1)),
    hprod.2.2 _ (Nat.mul_pos hF.1 hG.1) (compressible_product hF.2.1 hG.2.1)⟩

end LeanPapers.DirectSums.Lists
