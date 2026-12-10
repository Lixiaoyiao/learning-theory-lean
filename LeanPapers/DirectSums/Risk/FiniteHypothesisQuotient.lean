import LeanPapers.DirectSums.Risk.FiniteLogFreeUpper

/-! Equality profiles compress the observable distinctions of a finite hypothesis class. -/

open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FiniteHypothesisQuotient

variable {X Y : Type*} (H : Set (X → Y))

/-- A feature records the equality pattern of all pairs of candidate predictions. -/
def profile (x : X) (fg : ↥H × ↥H) : Bool :=
  decide (fg.1.val x = fg.2.val x)

abbrev Input := ↥(Set.range (profile H))
abbrev Label := ↥H → Bool

def input (x : X) : Input H := ⟨profile H x, ⟨x,rfl⟩⟩

/-- A label records which candidate predictions agree with the observation. -/
def label (z : X × Y) (f : ↥H) : Bool :=
  decide (f.val z.1 = z.2)

def encoded (f : ↥H) (u : Input H) : Label H := fun g => u.val (g,f)

def quotientClass : Set (Input H → Label H) := Set.range (encoded H)

def representative (u : Input H) : X := u.property.choose

theorem input_representative (u : Input H) : input H (representative H u) = u :=
  Subtype.ext u.property.choose_spec

theorem encoded_input (f : ↥H) (x : X) :
    encoded H f (input H x) = label H (x,f.val x) := rfl

theorem label_eq_iff (f : ↥H) (x : X) (y : Y) :
    label H (x,f.val x) = label H (x,y) ↔ f.val x = y := by
  constructor
  · intro h
    simpa [label] using (congrFun h f).symm
  · intro h
    rw [h]

/-- Choose a candidate at each finite profile and label code. The default also
belongs to the original class, so every decoded prediction is a class output. -/
def select (default : ↥H) (u : Input H) (w : Label H) : ↥H :=
  if h : ∃ f : ↥H, encoded H f u = w then h.choose else default

theorem select_spec (default : ↥H) (u : Input H) (w : Label H)
    (h : ∃ f : ↥H, encoded H f u = w) :
    encoded H (select H default u w) u = w := by
  unfold select
  rw [dif_pos h]
  exact h.choose_spec

def decode (default : ↥H) (x : X) (w : Label H) : Y :=
  (select H default (input H x) w).val x

theorem decode_label (default f : ↥H) (x : X) :
    decode H default x (label H (x,f.val x)) = f.val x := by
  apply (label_eq_iff H (select H default (input H x) (label H (x,f.val x))) x (f.val x)).mp
  exact select_spec H default (input H x) (label H (x,f.val x)) ⟨f,rfl⟩

theorem error_decode_le_of_match (default : ↥H) (x : X) (y : Y) (w : Label H)
    (hy : ∃ f : ↥H, f.val x = y) :
    error (decode H default x w) y ≤ error w (label H (x,y)) := by
  by_cases h : w = label H (x,y)
  · obtain ⟨f,hf⟩ := hy
    subst w
    rw [← hf,decode_label]
    simp [error]
  · simpa [error,h] using error_le_one (decode H default x w) y

theorem error_encoded_eq (f : ↥H) (z : X × Y) :
    error (encoded H f (input H z.1)) (label H z) = error (f.val z.1) z.2 := by
  rw [encoded_input]
  by_cases h : f.val z.1 = z.2
  · simp [h,error]
  · have he : label H (z.1,f.val z.1) ≠ label H z :=
      fun hh => h ((label_eq_iff H f z.1 z.2).1 hh)
    simp [h,he,error]

variable {H}

/-- Lifting a finite pseudocube through representatives preserves each deletion
fiber. Code equality at a profile is exactly label equality there. -/
theorem ds_atMost_quotient {q d : ℕ} (default : ↥H) (hD : DS.AtMost H q d) :
    DS.AtMost (quotientClass H) q d := by
  intro m h
  obtain ⟨u,rows,hC,hR⟩ := h
  have hInjective : Function.Injective (representative H) :=
    (show Function.LeftInverse (input H) (representative H) from input_representative H).injective
  let x : Fin m ↪ X := ⟨representative H ∘ u,hInjective.comp u.injective⟩
  let lift (a : Fin m → Label H) (i : Fin m) := decode H default (x i) (a i)
  have hCode (a : Fin m → Label H) (i : Fin m) (f : ↥H)
      (hf : ∀ j, a j = encoded H f (u j)) :
      a i = label H (x i,f.val (x i)) := by
    have hx : input H (x i) = u i := input_representative H (u i)
    rw [hf,← hx,encoded_input]
  have hRound (a : Fin m → Label H) (ha : a ∈ rows) (i : Fin m) :
      label H (x i,lift a i) = a i := by
    obtain ⟨_,⟨f,rfl⟩,hf⟩ := hR a ha
    have he := hCode a i f hf
    change label H (x i,decode H default (x i) (a i)) = a i
    rw [he,decode_label]
  refine hD m ⟨x,rows.image lift,⟨hC.nonempty.image _,?_⟩,?_⟩
  · intro a ha i
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e,he,hRows⟩ := hC.fiber b hb i
    refine ⟨fun t => lift (e t),?_,fun t => ?_⟩
    · intro t s hEq
      apply he
      funext j
      simpa only [hRound (e t) (hRows t).1 j,hRound (e s) (hRows s).1 j] using
        (congrArg (fun a : Fin m → Y => label H (x j,a j)) hEq :
          label H (x j,lift (e t) j) = label H (x j,lift (e s) j))
    · exact ⟨Finset.mem_image_of_mem _ (hRows t).1,
        fun j hj => congrArg (decode H default (x j)) ((hRows t).2 j hj)⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,⟨f,rfl⟩,hf⟩ := hR b hb
    refine ⟨f.val,f.property,fun i => ?_⟩
    change decode H default (x i) (b i) = f.val (x i)
    rw [hCode b i f hf,decode_label]

/-- Distinct encoded labels of a Natarajan witness lift to distinct genuine labels. -/
theorem natarajan_atMost_quotient {v : ℕ} (default : ↥H) (hN : natarajanAtMost H v) :
    natarajanAtMost (quotientClass H) v := by
  intro m u hu
  obtain ⟨w,hw,hR⟩ := hu
  let x (i : Fin m) := representative H (u i)
  let y (i : Fin m) (b : Bool) := decode H default (x i) (w i b)
  have hCode (b : Fin m → Bool) (f : ↥H) (hf : ∀ i, encoded H f (u i) = w i (b i))
      (i : Fin m) : w i (b i) = label H (x i,f.val (x i)) := by
    have hx : input H (x i) = u i := input_representative H (u i)
    rw [← hf,← hx,encoded_input]
  have hRound (i : Fin m) (b : Bool) : label H (x i,y i b) = w i b := by
    obtain ⟨_,⟨f,rfl⟩,hf⟩ := hR (fun _ => b)
    change label H (x i,decode H default (x i) (w i b)) = w i b
    rw [hCode (fun _ => b) f hf i,decode_label]
  apply hN m x
  refine ⟨y,fun i he => hw i ?_,fun b => ?_⟩
  · rw [← hRound i false,← hRound i true,he]
  · obtain ⟨_,⟨f,rfl⟩,hf⟩ := hR b
    refine ⟨f.val,f.property,fun i => ?_⟩
    change f.val (x i) = decode H default (x i) (w i (b i))
    rw [hCode b f hf i,decode_label]

end LeanPapers.DirectSums.Risk.FiniteHypothesisQuotient
