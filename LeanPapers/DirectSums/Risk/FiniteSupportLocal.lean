import LeanPapers.DirectSums.Risk.FiniteLogFreeUpper

/-! The finite theorem applies simultaneously to any prescribed finite family of
finitely supported laws, even in an arbitrary input and label space. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A finite probability law on atoms of any type. Zero-mass atoms may be listed. -/
structure FiniteAtomLaw (Z : Type*) where
  atoms : Finset Z
  law : Law ↥atoms

namespace FiniteAtomLaw

variable {X Y : Type*}

def populationLoss (p : FiniteAtomLaw (X × Y)) (f : X → Y) : ℝ :=
  p.law.expect (fun z => error (f z.val.1) z.val.2)

def expectedLoss {n : ℕ} (p : FiniteAtomLaw (X × Y)) (A : Learner X Y n) : ℝ :=
  (Law.pi (fun _ : Fin n => p.law)).expect (fun s => p.populationLoss (A (fun i => (s i).val)))

def agnosticExcess {n : ℕ} (H : Set (X → Y)) (p : FiniteAtomLaw (X × Y)) (A : Learner X Y n) : ℝ :=
  p.expectedLoss A - sInf (p.populationLoss '' H)

end FiniteAtomLaw

private theorem finiteRestriction_dimensions {X Y : Type*} (U : Finset X) (V : Finset Y)
    {H : Set (X → Y)} {T : Set (↥U → ↥V)} {d v : ℕ} (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hT : ∀ f ∈ T, ∃ h ∈ H, ∀ x : ↥U, (f x).val = h x.val) :
    DS.AtMost T 1 d ∧ natarajanAtMost T v := by
  constructor
  · intro m hs
    obtain ⟨x, S, hS, hreal⟩ := hs
    let lift (f : Fin m → ↥V) (i : Fin m) : Y := (f i).val
    have hlift : Function.Injective lift := fun f g he => funext (fun i => Subtype.ext (congrFun he i))
    apply hD m
    refine ⟨x.trans ⟨Subtype.val, Subtype.val_injective⟩, S.image lift, ⟨hS.nonempty.image _, ?_⟩, ?_⟩
    · intro a ha i
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, hrow⟩ := hS.fiber b hb i
      refine ⟨lift ∘ e, hlift.comp he, fun t => ⟨Finset.mem_image.mpr ⟨e t, (hrow t).1, rfl⟩, ?_⟩⟩
      exact fun j hj => congrArg Subtype.val ((hrow t).2 j hj)
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨f, hf, hf'⟩ := hreal b hb
      obtain ⟨h, hh, hfit⟩ := hT f hf
      exact ⟨h, hh, fun i => (congrArg Subtype.val (hf' i)).trans (hfit (x i))⟩
  · intro m x hs
    obtain ⟨lab, hne, hsel⟩ := hs
    apply hN m (Subtype.val ∘ x)
    refine ⟨fun i b => (lab i b).val, fun i => Subtype.val_injective.ne (hne i), fun b => ?_⟩
    obtain ⟨f,hf,he⟩ := hsel b
    obtain ⟨h,hh,hfit⟩ := hT f hf
    exact ⟨h, hh, fun i => (hfit (x i)).symm.trans (congrArg Subtype.val (he i))⟩

private theorem error_subtype_val {Y : Type*} (S : Finset Y) (a b : ↥S) : error a.val b.val = error a b := by
  by_cases he : a = b
  · subst b
    simp [error]
  · have hn : a.val ≠ b.val := Subtype.val_injective.ne he
    simp [error, he, hn]

/-- Any finite collection of finitely supported laws has a common learner with the
finite discrete theorem's bound. The eventual support-independent result compactifies
the space of rules and applies the finite intersection property to this statement. -/
theorem exists_learner_finiteAtomLaw_family {X Y : Type*} [Nonempty Y] {H : Set (X → Y)} (hH : H.Nonempty)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hn : 0 < n)
    (P : Finset (FiniteAtomLaw (X × Y))) :
    ∃ A : Learner X Y n, ∀ p ∈ P, ∀ h ∈ H,
      p.expectedLoss A ≤ p.populationLoss h + finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  let Z := P.biUnion FiniteAtomLaw.atoms
  let U := Z.image Prod.fst
  let pattern (h : X → Y) (z : ↥Z) := decide (h z.val.1 = z.val.2)
  let active := (Finset.univ : Finset (↥Z → Bool)).filter (fun b => b ∈ pattern '' H)
  have hrep (b : ↥active) : ∃ h ∈ H, pattern h = b.val := (Finset.mem_filter.mp b.property).2
  let repr (b : ↥active) := (hrep b).choose
  let representatives : Finset (X → Y) := Finset.univ.image repr
  let fallback := Classical.choice ‹Nonempty Y›
  let V := insert fallback ((Z.image Prod.snd) ∪ representatives.biUnion (fun h => U.image h))
  have is_representative (b : ↥active) : repr b ∈ representatives := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hmem (h : X → Y) (hh : h ∈ representatives) : h ∈ H := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hh
    exact (hrep b).choose_spec.1
  have hV (h : X → Y) (hh : h ∈ representatives) (a : ↥U) : h a.val ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ a.property⟩))
  let restrict (h : X → Y) (hh : h ∈ representatives) (a : ↥U) : ↥V := ⟨h a.val,hV h hh a⟩
  let T : Set (↥U → ↥V) := {f | ∃ h ∈ representatives, ∀ a : ↥U, (f a).val = h a.val}
  have hrepresent (h : X → Y) (hh : h ∈ H) : ∃ g ∈ representatives, pattern g = pattern h := by
    let b : ↥active := ⟨pattern h,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, rfl⟩⟩
    exact ⟨repr b, is_representative b, (hrep b).choose_spec.2⟩
  have hT : T.Nonempty := by
    obtain ⟨h,hh⟩ := hH
    obtain ⟨g,hg,_⟩ := hrepresent h hh
    exact ⟨restrict g hg, g, hg, fun _ => rfl⟩
  have hTD := finiteRestriction_dimensions U V hD hN (T := T) (fun _ ⟨g,hg,hfit⟩ => ⟨g,hmem g hg,hfit⟩)
  letI : Nonempty (↥V) := ⟨⟨fallback,Finset.mem_insert_self _ _⟩⟩
  obtain ⟨A,hA⟩ := exists_deterministic_logFree_agnosticUpper hT hd hTD.1 hTD.2 hv hn
  let extend (s : LabeledSample X Y n) (x : X) : Y :=
    if hx : x ∈ U then
      if hs : ∀ i, (s i).1 ∈ U ∧ (s i).2 ∈ V then
        (A (fun i => (⟨(s i).1,(hs i).1⟩, ⟨(s i).2,(hs i).2⟩)) ⟨x,hx⟩).val
      else fallback
    else fallback
  refine ⟨extend,fun p hp h hh => ?_⟩
  let intoZ (z : ↥p.atoms) : ↥Z := ⟨z.val,Finset.mem_biUnion.mpr ⟨p,hp,z.property⟩⟩
  let castX (z : ↥p.atoms) : ↥U := ⟨z.val.1,Finset.mem_image_of_mem _ (intoZ z).property⟩
  let castY (z : ↥p.atoms) : ↥V := ⟨z.val.2,Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (intoZ z).property))⟩
  let castPair (z : ↥p.atoms) := (castX z,castY z)
  let q := p.law.map castPair
  have hrestrict (s : Fin n → ↥p.atoms) (z : ↥p.atoms) :
      extend (fun i => (s i).val) z.val.1 = (A (fun i => castPair (s i)) (castX z)).val := by
    have hs (i : Fin n) : (s i).val.1 ∈ U ∧ (s i).val.2 ∈ V := ⟨(castX (s i)).property, (castY (s i)).property⟩
    have hx : z.val.1 ∈ U := (castX z).property
    simp only [extend, dif_pos hx, dif_pos hs, castPair, castX, castY]
  have he : p.expectedLoss extend = expectedLoss q A := by
    unfold FiniteAtomLaw.expectedLoss expectedLoss
    dsimp only [q]
    rw [← Law.map_pi]
    rw [Law.expect_map]
    apply congrArg (Law.pi fun _ : Fin n => p.law).expect
    funext s
    unfold FiniteAtomLaw.populationLoss populationLoss
    simp only [Function.comp_apply]
    rw [Law.expect_map]
    apply congrArg p.law.expect
    funext z
    change error (extend (fun i => (s i).val) z.val.1) z.val.2 =
      error (A (fun i => castPair (s i)) (castX z)) (castY z)
    rw [hrestrict s z]
    exact error_subtype_val V (A (fun i => castPair (s i)) (castX z)) (castY z)
  obtain ⟨g,hg,hpat⟩ := hrepresent h hh
  have hfit : populationLoss q (restrict g hg) = p.populationLoss h := by
    unfold populationLoss FiniteAtomLaw.populationLoss
    change (p.law.map castPair).expect _ = _
    rw [Law.expect_map]
    apply congrArg p.law.expect
    funext z
    have hz := congrFun hpat (intoZ z)
    change decide (g z.val.1 = z.val.2) = decide (h z.val.1 = z.val.2) at hz
    have hz' : (g z.val.1 = z.val.2) ↔ (h z.val.1 = z.val.2) :=
      ⟨fun h₀ => of_decide_eq_true (hz.symm.trans (decide_eq_true h₀)),
       fun h₀ => of_decide_eq_true (hz.trans (decide_eq_true h₀))⟩
    change error (restrict g hg (castX z)) (castY z) = error (h z.val.1) z.val.2
    rw [← error_subtype_val V]
    change error (g z.val.1) z.val.2 = _
    by_cases hz₀ : g z.val.1 = z.val.2
    · simp [error, hz₀, hz'.mp hz₀]
    · simp [error, hz₀, hz'.not.mp hz₀]
  have hl : sInf (populationLoss q '' T) ≤ p.populationLoss h := by
    rw [← hfit]
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨f, _, rfl⟩
      exact q.expect_nonneg _ (fun z => error_nonneg _ _)
    · exact ⟨restrict g hg, ⟨g,hg,fun _ => rfl⟩, rfl⟩
  have hq := hA q
  rw [agnosticExcess] at hq
  rw [he]
  linarith

end LeanPapers.DirectSums.Risk
