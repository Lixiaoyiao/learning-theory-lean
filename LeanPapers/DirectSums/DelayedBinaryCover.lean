import LeanPapers.DirectSums.SeedTemplates
import LeanPapers.DirectSums.SmallCoreSunflower

/-! Binary cover estimates from a finite zero-arc host. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators

namespace DelayedBinary

variable {X W : Type} [DecidableEq X] [Fintype W]

def support (e : W ↪ X) : Finset X := Finset.univ.map e

omit [DecidableEq X] in
theorem mem_support (e : W ↪ X) (x : X) : x ∈ support e ↔ ∃ w, e w = x := by
  simp [support]

def admissible (arc : W → W → Prop) (mask : X → X → Bool) (e : W ↪ X) : Prop :=
  ∀ u v, u ≠ v → (mask (e u) (e v) = false ↔ arc u v)

noncomputable def trace (mask : X → X → Bool) (P : Finset X) (x : X) : Option Bool := by
  classical
  exact if x ∈ P then some true else
    if ∀ u ∈ P, mask u x = false then some false else none

def conceptClass (mask : X → X → Bool) (family : Finset (Finset X)) : PartialClass X Bool :=
  trace mask '' (family : Set (Finset X))

def consistent (mask : X → X → Bool) (L : X → Finset Bool) (P : Finset X) : Prop :=
  ∀ x b, trace mask P x = some b → b ∈ L x

def compatible (mask : X → X → Bool) (family : Finset (Finset X)) : Prop :=
  ∀ P ∈ family, ∀ R ∈ family, ∀ x, trace mask P x = some false → trace mask R x ≠ some true

def badSunflower (mask : X → X → Bool) (family : Finset (Finset X)) (D l : ℕ) : Prop :=
  ∃ Q : Finset X, Q.card ≤ D ∧ ∃ H ⊆ family, H.card = l ∧
    (∀ P ∈ H, Q ⊆ P) ∧ DisjointPetals Q H ∧ compatible mask H

theorem trace_pos (mask : X → X → Bool) {P : Finset X} {x : X} :
    trace mask P x = some true ↔ x ∈ P := by
  unfold trace
  split
  · simp_all
  · split <;> simp_all

theorem trace_neg (mask : X → X → Bool) {P : Finset X} {x : X} :
    trace mask P x = some false ↔ x ∉ P ∧ ∀ u ∈ P, mask u x = false := by
  unfold trace
  by_cases h : x ∈ P
  · simp [h]
  · rw [if_neg h]
    by_cases hall : ∀ u ∈ P, mask u x = false <;> simp [h,hall]

def prediction (mask : X → X → Bool) (r : X × Bool) (z : X) : Bool :=
  if r.2 then if z = r.1 then true else mask r.1 z else false

/-- On at most T inputs the finite template supports have a unary cover
with at most twice as many tables as inputs. -/
theorem short_cover (mask : X → X → Bool) (family : Finset (Finset X))
    (arc : W → W → Prop) {T : ℕ}
    (hnocycle : ∀ n, 0 < n → n ≤ T → ∀ x, ¬SeedWalk arc n x x)
    (hreal : ∀ P ∈ family, ∃ e : W ↪ X, support e = P ∧ admissible arc mask e)
    (S : Finset X) (hS : S.card ≤ T) (hne : S.Nonempty) :
    LocalCover (conceptClass mask family) S 1 (2*S.card) := by
  classical
  let r (p : X × Bool) (x : X) : Finset Bool := {prediction mask p x}
  let tables := (S ×ˢ (Finset.univ : Finset Bool)).image r
  refine ⟨tables,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    simp [mul_comm]
  · intro L hL x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hL
    simp [r]
  · rintro f ⟨P,hP,rfl⟩
    have hP' : P ∈ family := hP
    let positives := S ∩ P
    by_cases hPos : positives.Nonempty
    · obtain ⟨e,he,hadm⟩ := hreal P hP'
      have fromCopy (x : ↑positives) : ∃ w, e w = x.val :=
        (mem_support e _).mp (he.symm ▸ (Finset.mem_inter.mp x.property).2)
      choose coord hcoord using fromCopy
      let error (u v : ↑positives) := u ≠ v ∧ mask u.val v.val = false
      have hSink : ∃ x : ↑positives, ∀ y : ↑positives, ¬error x y := by
        by_contra! h
        letI : Nonempty (↑positives) := hPos.to_subtype
        obtain ⟨n,hn,hcard,x,cycle⟩ := SeedWalk.exists_short_closed h
        apply hnocycle n hn ((by simpa using hcard : n ≤ positives.card).trans
          ((Finset.card_le_card Finset.inter_subset_left).trans hS)) (coord x)
        apply cycle.map coord
        intro u v huv
        have hne' : coord u ≠ coord v :=
          fun he => huv.1 (Subtype.ext ((hcoord u).symm.trans ((congrArg e he).trans (hcoord v))))
        exact (hadm _ _ hne').mp (by simpa only [hcoord] using huv.2)
      obtain ⟨x,hx⟩ := hSink
      have hxS := (Finset.mem_inter.mp x.property).1
      have hxP := (Finset.mem_inter.mp x.property).2
      refine ⟨r (x.val,true),Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨hxS,Finset.mem_univ _⟩),?_⟩
      intro y hy b h
      change b ∈ ({prediction mask (x.val,true) y} : Finset Bool)
      rw [Finset.mem_singleton]
      cases b with
      | false =>
        obtain ⟨hn,hneg⟩ := (trace_neg mask).mp h
        have hyx : y ≠ x.val := fun h => hn (h.symm ▸ hxP)
        simp [prediction,hyx,hneg _ hxP]
      | true =>
        have hyP := (trace_pos mask).mp h
        by_cases hyx : y = x.val
        · simp [prediction,hyx]
        · have hne' : x ≠ (⟨y,Finset.mem_inter.mpr ⟨hy,hyP⟩⟩ : ↑positives) :=
            fun h => hyx (congrArg Subtype.val h).symm
          have hm : mask x.val y = true := by
            cases heq : mask x.val y
            · exact False.elim (hx ⟨y,Finset.mem_inter.mpr ⟨hy,hyP⟩⟩ ⟨hne',heq⟩)
            · rfl
          simp [prediction,hyx,hm]
    · obtain ⟨x,hx⟩ := hne
      refine ⟨r (x,false),Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩),?_⟩
      intro y hy b hb
      cases b with
      | false => simp [r,prediction]
      | true => exact False.elim (hPos ⟨y,Finset.mem_inter.mpr ⟨hy,(trace_pos mask).mp hb⟩⟩)

variable [Fintype X]

/-- A unary cover cannot group more than the sunflower bound many concepts
in any one of its tables. -/
theorem cover_card_lower (mask : X → X → Bool) (family : Finset (Finset X))
    {s D l c : ℕ} (hs : D+1 ≤ s) (hc : ∀ P ∈ family, P.card = s)
    (havoid : ¬badSunflower mask family D l)
    (hcover : LocalCover (conceptClass mask family) Finset.univ 1 c) :
    family.card ≤ c * ((s*l)^(D+1) * (Fintype.card X)^(s-(D+1))) := by
  classical
  obtain ⟨L,hL,hwidth,hfit⟩ := hcover
  let parts (t : X → Finset Bool) := family.filter (consistent mask t)
  have hsub : family ⊆ L.biUnion parts := by
    intro P hP
    obtain ⟨t,ht,hs⟩ := hfit (trace mask P) ⟨P,hP,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
      ⟨hP,fun x b => hs x (Finset.mem_univ x) b⟩⟩
  have hbound (t : X → Finset Bool) (ht : t ∈ L) :
      (parts t).card ≤ (s*l)^(D+1) * (Fintype.card X)^(s-(D+1)) := by
    apply card_le_of_no_small_core_sunflower (parts t) hs
    · intro P hp
      exact hc P (Finset.mem_filter.mp hp).1
    · intro Q hQ H hH hsub' hdis
      by_contra! hBig
      obtain ⟨H',hH',hCard⟩ := Finset.exists_subset_card_eq hBig
      have hIncl : H' ⊆ family := hH'.trans (hH.trans (Finset.filter_subset _ _))
      refine havoid ⟨Q,by omega,H',hIncl,hCard,fun P hP => hsub' P (hH' hP),?_,?_⟩
      · intro P hP R hR hPR
        exact hdis (hH' hP) (hH' hR) hPR
      · intro P hP R hR x hn hp
        have h1 := (Finset.mem_filter.mp (hH (hH' hP))).2 x false hn
        have h2 := (Finset.mem_filter.mp (hH (hH' hR))).2 x true hp
        have hCard : (2 : ℕ) ≤ (t x).card := by
          calc
            2 = ({false,true} : Finset Bool).card := by decide
            _ ≤ (t x).card := Finset.card_le_card (by simp [Finset.insert_subset,h1,h2])
        have hSmall := hwidth t ht x (Finset.mem_univ _)
        omega
  calc
    family.card ≤ (L.biUnion parts).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ L, (parts t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ L, ((s*l)^(D+1) * (Fintype.card X)^(s-(D+1))) :=
      Finset.sum_le_sum hbound
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hL

end DelayedBinary

end LeanPapers.DirectSums.Lists
