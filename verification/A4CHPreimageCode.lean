import A4CHConceptCoding

/-! Internal functions coding binary-labelled Borel concepts by their
natural-coordinate Borel preimages. -/

open Lattice A4Borel
open scoped bSet Flypitch

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 500000

private theorem eq_of_mem_implications {Γ : B} {A C : bSet B}
    (hAC : ∀ z : bSet B, Γ ⊓ (z ∈ᴮ A) ≤ z ∈ᴮ C)
    (hCA : ∀ z : bSet B, Γ ⊓ (z ∈ᴮ C) ≤ z ∈ᴮ A) :
    Γ ≤ A =ᴮ C := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    exact le_iInf fun z => deduction.mp (hAC z)
  · rw [bSet.subset_unfold']
    exact le_iInf fun z => deduction.mp (hCA z)

private theorem namedCoordinate_congr {Γ : B} {n m : bSet B} (h : Γ ≤ n =ᴮ m) :
    Γ ≤ namedCoordinate n =ᴮ namedCoordinate m := by
  apply eq_of_mem_implications
  · intro z
    rw [namedCoordinate_mem,namedCoordinate_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (inf_le_left.trans h) bSet.bv_refl (inf_le_right.trans inf_le_right))
  · intro z
    rw [namedCoordinate_mem,namedCoordinate_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl (inf_le_right.trans inf_le_right))

/-- The actual set of bit-coordinate generators on the binary reals. -/
def namedCoordinateGenerators : bSet B :=
  bSet.check'' (fun n : ℕ => namedCoordinate (bSet.of_nat n))

theorem namedCoordinate_mem_generators {Γ : B} {n : bSet B} (h : Γ ≤ n ∈ᴮ bSet.omega) :
    Γ ≤ namedCoordinate n ∈ᴮ namedCoordinateGenerators := by
  rw [bSet.mem_unfold] at h
  apply h.trans
  apply iSup_le
  intro i
  have he := namedCoordinate_congr (bSet.bv_symm
    (show (bSet.omega : bSet B).bval i ⊓ (n =ᴮ (bSet.omega : bSet B).func i) ≤
      n =ᴮ (bSet.omega : bSet B).func i from inf_le_right))
  exact bSet.mem_congr he bSet.bv_refl
    (le_top.trans (show (⊤ : B) ≤ namedCoordinate (bSet.omega.func i) ∈ᴮ namedCoordinateGenerators from
      bSet.mem_mk' namedCoordinateGenerators i.down))

private theorem coordinateGenerators_subsets :
    (⊤ : B) ≤ (namedCoordinateGenerators : bSet B) ⊆ᴮ bSet.bv_powerset binaryReals := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,bSet.mem_unfold]
  apply iSup_le
  intro n
  have he : (namedCoordinateGenerators : bSet B).bval n ⊓ (z =ᴮ namedCoordinate (bSet.of_nat n)) ≤
      namedCoordinate (bSet.of_nat n) =ᴮ z := bSet.bv_symm inf_le_right
  have hp : (⊤ : B) ≤ namedCoordinate (bSet.of_nat n) ∈ᴮ bSet.bv_powerset (binaryReals : bSet B) :=
    bSet.bv_powerset_spec.mp bSet.subset.mk_subset
  exact bSet.mem_congr he bSet.bv_refl (le_top.trans hp)

private theorem outputIn_ext_point (f U : bSet B) : bSet.B_ext (fun x => namedOutputIn f x U) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)

private theorem outputIn_transport {Γ : B} {f g x U V : bSet B}
    (hf : Γ ≤ f =ᴮ g) (hu : Γ ≤ U =ᴮ V) (h : Γ ≤ namedOutputIn f x U) :
    Γ ≤ namedOutputIn g x V := by
  refine (le_inf h le_rfl).trans ?_
  unfold namedOutputIn
  rw [iSup_inf_eq']
  apply iSup_le
  intro y
  exact le_iSup_of_le y (le_inf
    (bSet.mem_congr bSet.bv_refl (inf_le_right.trans hu) (inf_le_left.trans inf_le_left))
    (bSet.mem_congr bSet.bv_refl (inf_le_right.trans hf) (inf_le_left.trans inf_le_right)))

/-- An extensional preimage is built as a subset of the named source. -/
def namedPreimage (f X U : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun i => namedOutputIn f (X.func i) U)

theorem namedPreimage_mem (f X U x : bSet B) :
    (x ∈ᴮ namedPreimage f X U) = (x ∈ᴮ X) ⊓ namedOutputIn f x U :=
  comprehension_mem_value X _ (outputIn_ext_point f U) x

private theorem namedPreimage_congr {Γ : B} (X : bSet B) {f g U V : bSet B}
    (hf : Γ ≤ f =ᴮ g) (hu : Γ ≤ U =ᴮ V) : Γ ≤ namedPreimage f X U =ᴮ namedPreimage g X V := by
  apply eq_of_mem_implications
  · intro z
    rw [namedPreimage_mem,namedPreimage_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      (outputIn_transport (inf_le_left.trans hf) (inf_le_left.trans hu) (inf_le_right.trans inf_le_right))
  · intro z
    rw [namedPreimage_mem,namedPreimage_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      (outputIn_transport (bSet.bv_symm (inf_le_left.trans hf)) (bSet.bv_symm (inf_le_left.trans hu))
        (inf_le_right.trans inf_le_right))

theorem namedPreimage_unique {Γ : B} {f X U A : bSet B} (h : Γ ≤ conceptPreimageValue f X U A) :
    Γ ≤ A =ᴮ namedPreimage f X U := by
  apply eq_of_mem_implications
  · intro z
    rw [namedPreimage_mem]
    have hz := (h.trans (iInf_le _ z)).trans biimp_mp
    exact (le_inf (inf_le_left.trans hz) inf_le_right).trans bv_imp_elim
  · intro z
    rw [namedPreimage_mem]
    have hz := (h.trans (iInf_le _ z)).trans biimp_mpr
    exact (le_inf (inf_le_left.trans hz) inf_le_right).trans bv_imp_elim

private def namedValueGraph (X : bSet B) (F : bSet B → bSet B)
    (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) : bSet B :=
  bSet.functionMk (fun i => F (X.func i)) (fun i j => hF (X.func i) (X.func j))

private theorem namedValueGraph_lookup (X : bSet B) (F : bSet B → bSet B)
    (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) (a : bSet B) :
    (a ∈ᴮ X) ≤ bSet.pair a (F a) ∈ᴮ namedValueGraph X F hF := by
  nth_rw 1 [bSet.mem_unfold]
  apply iSup_le
  intro i
  have he : X.bval i ⊓ (a =ᴮ X.func i) ≤ X.func i =ᴮ a := bSet.bv_symm inf_le_right
  have hMem : X.bval i ≤ bSet.pair (X.func i) (F (X.func i)) ∈ᴮ namedValueGraph X F hF := by
    exact bSet.functionMk_self (u := X) (F := fun j => F (X.func j))
      (h_congr := fun j k => hF (X.func j) (X.func k)) (i := i)
  exact bSet.mem_congr (bSet.pair_congr he (he.trans (hF (X.func i) a))) bSet.bv_refl
    (inf_le_left.trans hMem)

private theorem namedValueGraph_is_function {Γ : B} {X Y : bSet B} (F : bSet B → bSet B)
    (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) (hValue : ∀ a, Γ ⊓ (a ∈ᴮ X) ≤ F a ∈ᴮ Y) :
    Γ ≤ bSet.is_function X Y (namedValueGraph X F hF) := by
  apply le_inf
  · apply le_inf (le_top.trans (bSet.functionMk_is_func _ _))
    apply le_iInf
    intro a
    rw [← deduction]
    exact le_iSup_of_le (F a) (le_inf (hValue a) (inf_le_right.trans (namedValueGraph_lookup X F hF a)))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro p
    rw [← deduction,bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro i
    let Δ := Γ ⊓ (X.bval i ⊓ (p =ᴮ bSet.pair (X.func i) (F (X.func i))))
    have ha : Δ ≤ X.func i ∈ᴮ X := (inf_le_right.trans inf_le_left).trans (bSet.mem_mk' X i)
    have hval : Δ ≤ F (X.func i) ∈ᴮ Y := (le_inf inf_le_left ha).trans (hValue (X.func i))
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl (bSet.prod_mem ha hval)

private theorem namedValueGraph_congr {Γ : B} {X : bSet B} {F G : bSet B → bSet B}
    (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) (hG : ∀ a b, (a =ᴮ b) ≤ G a =ᴮ G b)
    (h : ∀ a, Γ ≤ F a =ᴮ G a) : Γ ≤ namedValueGraph X F hF =ᴮ namedValueGraph X G hG := by
  have step {F G : bSet B → bSet B}
      (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) (hG : ∀ a b, (a =ᴮ b) ≤ G a =ᴮ G b)
      (h : ∀ a, Γ ≤ F a =ᴮ G a) :
      Γ ≤ namedValueGraph X F hF ⊆ᴮ namedValueGraph X G hG := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro p
    rw [← deduction,bSet.mem_unfold,inf_iSup_eq']
    apply iSup_le
    intro i
    let Δ := Γ ⊓ (X.bval i ⊓ (p =ᴮ bSet.pair (X.func i) (F (X.func i))))
    have hp : Δ ≤ p =ᴮ bSet.pair (X.func i) (F (X.func i)) := inf_le_right.trans inf_le_right
    have he : Δ ≤ bSet.pair (X.func i) (F (X.func i)) =ᴮ bSet.pair (X.func i) (G (X.func i)) :=
      bSet.pair_congr bSet.bv_refl (inf_le_left.trans (h (X.func i)))
    have hm : Δ ≤ bSet.pair (X.func i) (G (X.func i)) ∈ᴮ namedValueGraph X G hG :=
      (inf_le_right.trans inf_le_left).trans (bSet.functionMk_self (u := X) (F := fun j => G (X.func j))
        (h_congr := fun j k => hG (X.func j) (X.func k)) (i := i))
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hp he)) bSet.bv_refl hm
  exact bSet.subset_ext (step hF hG h) (step hG hF (fun a => bSet.bv_symm (h a)))

private theorem coordinatePreimage_congr (X f : bSet B) (a b : bSet B) :
    (a =ᴮ b) ≤ namedPreimage f X (namedCoordinate a) =ᴮ namedPreimage f X (namedCoordinate b) :=
  namedPreimage_congr X bSet.bv_refl (namedCoordinate_congr le_rfl)

/-- The actual graph of the natural-indexed sequence of coordinate preimages. -/
def coordinatePreimageSequence (X f : bSet B) : bSet B :=
  namedValueGraph bSet.omega (fun n => namedPreimage f X (namedCoordinate n)) (coordinatePreimage_congr X f)

theorem coordinatePreimageSequence_lookup (X f n : bSet B) :
    (n ∈ᴮ bSet.omega) ≤ bSet.pair n (namedPreimage f X (namedCoordinate n)) ∈ᴮ coordinatePreimageSequence X f :=
  namedValueGraph_lookup bSet.omega (fun n => namedPreimage f X (namedCoordinate n)) (coordinatePreimage_congr X f) n

private theorem coordinatePreimageSequence_congr {Γ : B} (X : bSet B) {f g : bSet B}
    (h : Γ ≤ f =ᴮ g) : Γ ≤ coordinatePreimageSequence X f =ᴮ coordinatePreimageSequence X g :=
  namedValueGraph_congr (coordinatePreimage_congr X f) (coordinatePreimage_congr X g)
    (fun _ => namedPreimage_congr X h bSet.bv_refl)

/-- A measurable concept yields an internal function from omega into
the input Borel `sigma`-algebra. -/
theorem coordinatePreimageSequence_is_function {Γ : B} {X GX f : bSet B}
    (hf : Γ ≤ f ∈ᴮ namedBorelConcepts X binaryReals GX namedCoordinateGenerators) :
    Γ ≤ bSet.is_function bSet.omega (generatedBorelName X GX) (coordinatePreimageSequence X f) := by
  let S := generatedBorelName X GX
  let T := generatedBorelName binaryReals (namedCoordinateGenerators : bSet B)
  have hMeas : Γ ≤ conceptMeasurableValue f X S T := hf.trans ((namedBorelConcepts_mem _ _ _ _ _).le.trans inf_le_right)
  apply namedValueGraph_is_function (fun n => namedPreimage f X (namedCoordinate n)) (coordinatePreimage_congr X f)
  intro n
  let Δ := Γ ⊓ (n ∈ᴮ bSet.omega)
  let U := namedCoordinate n
  have hU : Δ ≤ U ∈ᴮ T := bSet.mem_of_mem_subset
    (le_top.trans (generatedBorelName_contains coordinateGenerators_subsets)) (namedCoordinate_mem_generators inf_le_right)
  have hA : Δ ≤ ⨆ A : bSet B, (A ∈ᴮ S) ⊓ conceptPreimageValue f X U A :=
    (le_inf (inf_le_left.trans (hMeas.trans (iInf_le _ U))) hU).trans bv_imp_elim
  refine (le_inf le_rfl hA).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro A
  exact bSet.mem_congr (namedPreimage_unique (inf_le_right.trans inf_le_right)) bSet.bv_refl (inf_le_right.trans inf_le_left)

theorem coordinatePreimageSequence_injective {Γ : B} {X f g : bSet B}
    (hf : Γ ≤ bSet.is_function X binaryReals f) (hg : Γ ≤ bSet.is_function X binaryReals g)
    (hCode : Γ ≤ coordinatePreimageSequence X f =ᴮ coordinatePreimageSequence X g) :
    Γ ≤ f =ᴮ g := by
  apply concept_eq_of_coordinatePreimages hf hg
  unfold agreesOnCoordinatePreimages
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_iInf
  intro n
  rw [← deduction]
  let Δ := (Γ ⊓ (x ∈ᴮ X)) ⊓ (n ∈ᴮ bSet.omega)
  let U := namedCoordinate n
  let A := namedPreimage f X U
  let C := namedPreimage g X U
  have hA : Δ ≤ bSet.pair n A ∈ᴮ coordinatePreimageSequence X f :=
    inf_le_right.trans (coordinatePreimageSequence_lookup X f n)
  have hC : Δ ≤ bSet.pair n C ∈ᴮ coordinatePreimageSequence X g :=
    inf_le_right.trans (coordinatePreimageSequence_lookup X g n)
  have hF : Δ ≤ bSet.is_func (coordinatePreimageSequence X f) :=
    le_top.trans (bSet.functionMk_is_func (u := bSet.omega) (fun i => namedPreimage f X (namedCoordinate (bSet.omega.func i)))
      (fun i j => coordinatePreimage_congr X f (bSet.omega.func i) (bSet.omega.func j)))
  have hAC : Δ ≤ A =ᴮ C := bSet.eq_of_is_func_of_eq hF bSet.bv_refl hA
    (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hCode))) hC)
  apply le_inf
  · rw [← deduction]
    have h : Δ ⊓ namedOutputIn f x U ≤ x ∈ᴮ A := (le_inf
      (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right).trans_eq (namedPreimage_mem f X U x).symm
    exact (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hAC) h).trans ((namedPreimage_mem g X U x).le.trans inf_le_right)
  · rw [← deduction]
    have h : Δ ⊓ namedOutputIn g x U ≤ x ∈ᴮ C := (le_inf
      (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right).trans_eq (namedPreimage_mem g X U x).symm
    exact (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hAC)) h).trans
      ((namedPreimage_mem f X U x).le.trans inf_le_right)

/-- An actual internal map from the Borel concepts to the set of their
natural-indexed Borel preimage sequences. -/
def namedBorelPreimageCode (X GX : bSet B) : bSet B :=
  namedValueGraph (namedBorelConcepts X binaryReals GX namedCoordinateGenerators) (coordinatePreimageSequence X)
    (fun _ _ => coordinatePreimageSequence_congr X le_rfl)

theorem namedBorelPreimageCode_is_function (X GX : bSet B) :
    (⊤ : B) ≤ bSet.is_function (namedBorelConcepts X binaryReals GX namedCoordinateGenerators)
      (bSet.functions bSet.omega (generatedBorelName X GX)) (namedBorelPreimageCode X GX) := by
  apply namedValueGraph_is_function
  intro f
  exact bSet.mem_functions_iff.mpr (coordinatePreimageSequence_is_function inf_le_right)

/-- The actual graph injects the binary-labelled Borel concepts into
the internal sequences of Borel sets in the input space. -/
theorem namedBorelPreimageCode_is_injective (X GX : bSet B) :
    (⊤ : B) ≤ bSet.is_injective_function (namedBorelConcepts X binaryReals GX namedCoordinateGenerators)
      (bSet.functions bSet.omega (generatedBorelName X GX)) (namedBorelPreimageCode X GX) := by
  let H := namedBorelConcepts X binaryReals GX (namedCoordinateGenerators : bSet B)
  let S := bSet.functions bSet.omega (generatedBorelName X GX)
  let F := namedBorelPreimageCode X GX
  have hF : (⊤ : B) ≤ bSet.is_function H S F := namedBorelPreimageCode_is_function X GX
  apply le_inf hF
  apply le_iInf
  intro f
  apply le_iInf
  intro g
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  rw [← deduction,top_inf_eq]
  let Δ := ((bSet.pair f p ∈ᴮ F) ⊓ (bSet.pair g q ∈ᴮ F)) ⊓ (p =ᴮ q)
  have hDf : Δ ≤ bSet.pair f p ∈ᴮ F := inf_le_left.trans inf_le_left
  have hDg : Δ ≤ bSet.pair g q ∈ᴮ F := inf_le_left.trans inf_le_right
  have hhF : Δ ≤ bSet.is_function H S F := le_top.trans hF
  have hMf := bSet.mem_domain_of_is_function hDf hhF
  have hMg := bSet.mem_domain_of_is_function hDg hhF
  have hPairf : Δ ≤ bSet.pair f (coordinatePreimageSequence X f) ∈ᴮ F :=
    hMf.trans (namedValueGraph_lookup H _ _ f)
  have hPairg : Δ ≤ bSet.pair g (coordinatePreimageSequence X g) ∈ᴮ F :=
    hMg.trans (namedValueGraph_lookup H _ _ g)
  have heF := bSet.eq_of_is_function_of_eq hhF bSet.bv_refl hPairf hDf
  have heG := bSet.eq_of_is_function_of_eq hhF bSet.bv_refl hDg hPairg
  have hf : Δ ≤ bSet.is_function X binaryReals f := hMf.trans ((namedBorelConcepts_mem_function _ _ _ _ _).le.trans inf_le_left)
  have hg : Δ ≤ bSet.is_function X binaryReals g := hMg.trans ((namedBorelConcepts_mem_function _ _ _ _ _).le.trans inf_le_left)
  exact coordinatePreimageSequence_injective hf hg (bSet.bv_trans heF (bSet.bv_trans inf_le_right heG))

theorem namedBorelConcepts_injects_preimageSequences (X GX : bSet B) :
    (⊤ : B) ≤ bSet.injects_into (namedBorelConcepts X binaryReals GX namedCoordinateGenerators)
      (bSet.functions bSet.omega (generatedBorelName X GX)) := by
  have h := namedBorelPreimageCode_is_injective X GX
  exact le_iSup_of_le (namedBorelPreimageCode X GX)
    (le_inf (bSet.is_func'_of_is_function (h.trans inf_le_left)) (h.trans inf_le_right))

/-- Reify a Boolean-extensional computation on names as an internal
injection when its output lies in the codomain and determines its input. -/
theorem injectionFromNamedValues {Γ : B} {X Y : bSet B} (F : bSet B → bSet B)
    (hF : ∀ a b, (a =ᴮ b) ≤ F a =ᴮ F b) (hValue : ∀ a, Γ ⊓ (a ∈ᴮ X) ≤ F a ∈ᴮ Y)
    (hInject : ∀ {Δ : B} {a b : bSet B}, Δ ≤ Γ → Δ ≤ a ∈ᴮ X → Δ ≤ b ∈ᴮ X →
      Δ ≤ F a =ᴮ F b → Δ ≤ a =ᴮ b) : Γ ≤ bSet.injects_into X Y := by
  let G := namedValueGraph X F hF
  have hG : Γ ≤ bSet.is_function X Y G := namedValueGraph_is_function F hF hValue
  apply le_iSup_of_le G
  apply le_inf (bSet.is_func'_of_is_function hG)
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  rw [← deduction]
  let Δ := Γ ⊓ (((bSet.pair a p ∈ᴮ G) ⊓ (bSet.pair b q ∈ᴮ G)) ⊓ (p =ᴮ q))
  have ha : Δ ≤ bSet.pair a p ∈ᴮ G := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hb : Δ ≤ bSet.pair b q ∈ᴮ G := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hd : Δ ≤ Γ := inf_le_left
  have hFun : Δ ≤ bSet.is_function X Y G := hd.trans hG
  have haX := bSet.mem_domain_of_is_function ha hFun
  have hbX := bSet.mem_domain_of_is_function hb hFun
  have heA := bSet.eq_of_is_function_of_eq hFun bSet.bv_refl
    (haX.trans (namedValueGraph_lookup X F hF a)) ha
  have heB := bSet.eq_of_is_function_of_eq hFun bSet.bv_refl hb
    (hbX.trans (namedValueGraph_lookup X F hF b))
  exact hInject hd haX hbX (bSet.bv_trans heA (bSet.bv_trans (inf_le_right.trans inf_le_right) heB))

#print axioms namedPreimage_mem
#print axioms coordinatePreimageSequence_is_function
#print axioms coordinatePreimageSequence_injective
#print axioms namedBorelPreimageCode_is_function
#print axioms namedBorelConcepts_injects_preimageSequences

end A4CH
