import A4CHNamedNestedTupleEncoding

/-! The literal first-order coordinatewise lift of a typed base
readout to the existing split IID product graph. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

/-- Arguments are the output, coordinate index, nested tuple, length
and coordinate carrier. -/
def nestedTupleCoordinateFormula : F 5 :=
  bd_ex (bd_and
    (PaperFormula.instantiate iidStageTypedFunctionFormula (.cons (v 0) (.cons (v 4) (.cons (v 5) .nil))))
    (bd_and (PaperFormula.instantiate nestedTupleEncodingFormula (.cons (v 3) (.cons (v 4) (.cons (v 0) .nil))))
      (mem' (pair' (v 2) (v 1)) (v 0))))

private def coordinateValue (r : ℕ) (i : bSet B) (z X y : bSet B) : B :=
  boolean_realize_bounded_formula (S := V B)
    (.cons y (.cons i (.cons z (.cons (bSet.of_nat r) (.cons X .nil)))))
    nestedTupleCoordinateFormula .nil

private theorem nestedTupleCoordinateFormula_value (r : ℕ) (i z X y : bSet B) :
    coordinateValue r i z X y =
      ⨆ p : bSet B, (p ∈ᴮ namedIidTrainingTuple X r) ⊓
        (boolean_realize_bounded_formula (S := V B) (.cons z (.cons (bSet.of_nat r) (.cons p .nil)))
          nestedTupleEncodingFormula .nil ⊓ (bSet.pair i y ∈ᴮ p)) := by
  have hTyped (p : bSet B) : bSet.is_function (bSet.of_nat r) X p = (p ∈ᴮ namedIidTrainingTuple X r) := by
    rw [← iidStage_memOfFunctions]
    exact le_antisymm
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (namedIidTrainingTuple_eq_functions_nat X r)) le_rfl)
      (bSet.mem_congr bSet.bv_refl (namedIidTrainingTuple_eq_functions_nat X r) le_rfl)
  simp only [coordinateValue,nestedTupleCoordinateFormula,PaperFormula.realize_instantiate,DVec.map,
    iidStageTypedFunctionFormula_realize,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,
    DVec.nth,V_exists,hTyped]

private theorem coordinateValue_eq {Γ : B} (r : ℕ) (i : Fin r) (z X y : bSet B)
    (a : Fin r → bSet B) (hz : Γ ≤ z =ᴮ atomicTupleName r a) (ha : ∀ i, Γ ≤ a i ∈ᴮ X) :
    Γ ⊓ coordinateValue r (bSet.of_nat i.val) z X y = Γ ⊓ (y =ᴮ a i) := by
  rw [nestedTupleCoordinateFormula_value,inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro p
    let L := boolean_realize_bounded_formula (S := V B) (.cons z (.cons (bSet.of_nat r) (.cons p .nil)))
      nestedTupleEncodingFormula .nil
    let D := Γ ⊓ ((p ∈ᴮ namedIidTrainingTuple X r) ⊓ (L ⊓ (bSet.pair (bSet.of_nat i.val) y ∈ᴮ p)))
    obtain ⟨b,_,hb⟩ := namedTrainingArrayGraph_exists (inf_le_right.trans inf_le_left :
      D ≤ p ∈ᴮ namedIidTrainingTuple X r)
    have hB : D ≤ z =ᴮ atomicTupleName r b :=
      ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq
        (nestedTupleEncodingFormula_realize_checked r z p b hb)).trans inf_le_right
    have hEq : D ≤ b i =ᴮ a i := (bSet.bv_trans (bSet.bv_symm hB) (inf_le_left.trans hz)).trans
      (atomicTupleName_component_eq_on r b a i)
    have hy : D ≤ y =ᴮ b i := by
      rw [← namedTrainingArrayGraph_mem_pair b i]
      exact bSet.mem_congr bSet.bv_refl hb (inf_le_right.trans (inf_le_right.trans inf_le_right))
    exact le_inf inf_le_left (bSet.bv_trans hy hEq)
  · apply le_iSup_of_le (namedTrainingArrayGraph a)
    refine le_inf inf_le_left (le_inf (inf_le_left.trans (namedTrainingArrayGraph_typed a ha)) (le_inf ?_ ?_))
    · exact ((le_inf inf_le_left (inf_le_left.trans hz)).trans_eq
        (nestedTupleEncodingFormula_realize_checked r z (namedTrainingArrayGraph a) a bSet.bv_refl).symm).trans inf_le_right
    · rw [namedTrainingArrayGraph_mem_pair a i]
      exact inf_le_right

/-- A typed arbitrary nested name has the named value read from any
chosen decoding, on the entire condition where the decoding is typed. -/
theorem nestedTupleCoordinateFormula_realize_checked {Γ : B} (r : ℕ) (i : Fin r) (z X y : bSet B)
    (a : Fin r → bSet B) (hz : Γ ≤ z =ᴮ atomicTupleName r a) (ha : ∀ i, Γ ≤ a i ∈ᴮ X) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (.cons y (.cons (bSet.of_nat i.val) (.cons z (.cons (bSet.of_nat r) (.cons X .nil)))))
      nestedTupleCoordinateFormula .nil = Γ ⊓ (y =ᴮ a i) :=
  coordinateValue_eq r i z X y a hz ha

private def coordinateAt {n : ℕ} (y i z r X : Tm n) : F n :=
  PaperFormula.instantiate nestedTupleCoordinateFormula (.cons y (.cons i (.cons z (.cons r (.cons X .nil)))))

private def productEvalAtBody : F 15 :=
  bd_and
    (bd_and (coordinateAt (v 3) (v 4) (v 6) (v 5) (v 10))
      (coordinateAt (v 2) (v 4) (v 7) (v 5) (v 11)))
    (bd_and (bd_and (coordinateAt (v 1) (v 4) (v 8) (v 5) (v 12))
      (coordinateAt (v 0) (v 4) (v 9) (v 5) (v 13)))
      (mem' (pair' (pair' (v 3) (pair' (v 2) (v 1))) (v 0)) (v 14)))

private def productEvalAtFormula : F 11 :=
  bd_ex (bd_ex (bd_ex (bd_ex productEvalAtBody)))

private def productEvalFormula : F 10 :=
  bd_all (bd_imp (mem' (v 0) (v 1)) productEvalAtFormula)

private def evalValue (r : ℕ) (t s x y T S X Y g : bSet B) : B :=
  ⨅ i : Fin r, ⨆ p : bSet B, ⨆ a : bSet B, ⨆ b : bSet B, ⨆ c : bSet B,
    ((coordinateValue r (bSet.of_nat i.val) t T p) ⊓ (coordinateValue r (bSet.of_nat i.val) s S a)) ⊓
    (((coordinateValue r (bSet.of_nat i.val) x X b) ⊓ (coordinateValue r (bSet.of_nat i.val) y Y c)) ⊓
      (bSet.pair (bSet.pair p (bSet.pair a b)) c ∈ᴮ g))

private theorem productEvalFormula_value (r : ℕ) (t s x y T S X Y g : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat r) (.cons t (.cons s (.cons x (.cons y (.cons T (.cons S (.cons X (.cons Y (.cons g .nil))))))))))
      productEvalFormula .nil = evalValue r t s x y T S X Y g := by
  simp only [productEvalFormula,boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,DVec.nth,V_forall]
  rw [splitIid_checkedFiniteForall r _ (B_ext_left_realize_bounded_formula productEvalAtFormula _)]
  simp only [productEvalAtFormula,productEvalAtBody,evalValue,coordinateAt,coordinateValue,
    PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

private abbrev splitKey (t s x : bSet B) : bSet B := bSet.pair t (bSet.pair s x)
private abbrev splitRow (t s x y : bSet B) : bSet B := bSet.pair (splitKey t s x) y

set_option maxHeartbeats 1700000 in
private theorem evalValue_coords {Γ : B} (r : ℕ) (t s x y T S X Y g : bSet B)
    (p a b c : Fin r → bSet B)
    (ht : Γ ≤ t =ᴮ atomicTupleName r p) (hs : Γ ≤ s =ᴮ atomicTupleName r a)
    (hx : Γ ≤ x =ᴮ atomicTupleName r b) (hy : Γ ≤ y =ᴮ atomicTupleName r c)
    (hT : ∀ i, Γ ≤ p i ∈ᴮ T) (hS : ∀ i, Γ ≤ a i ∈ᴮ S)
    (hX : ∀ i, Γ ≤ b i ∈ᴮ X) (hY : ∀ i, Γ ≤ c i ∈ᴮ Y) :
    Γ ⊓ evalValue r t s x y T S X Y g = Γ ⊓ ⨅ i, splitRow (p i) (a i) (b i) (c i) ∈ᴮ g := by
  apply le_antisymm
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    refine (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans ?_
    simp only [inf_iSup_eq']
    apply iSup_le
    intro f
    apply iSup_le
    intro u
    apply iSup_le
    intro v'
    apply iSup_le
    intro w
    let P := coordinateValue r (bSet.of_nat i.val) t T f
    let A := coordinateValue r (bSet.of_nat i.val) s S u
    let V := coordinateValue r (bSet.of_nat i.val) x X v'
    let C := coordinateValue r (bSet.of_nat i.val) y Y w
    let H := Γ ⊓ ((P ⊓ A) ⊓ ((V ⊓ C) ⊓ (splitRow f u v' w ∈ᴮ g)))
    have hp : H ≤ f =ᴮ p i := ((le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq
      (coordinateValue_eq r i t T f p ht hT)).trans inf_le_right
    have ha : H ≤ u =ᴮ a i := ((le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq
      (coordinateValue_eq r i s S u a hs hS)).trans inf_le_right
    have hb : H ≤ v' =ᴮ b i := ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))).trans_eq
      (coordinateValue_eq r i x X v' b hx hX)).trans inf_le_right
    have hc : H ≤ w =ᴮ c i := ((le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))).trans_eq
      (coordinateValue_eq r i y Y w c hy hY)).trans inf_le_right
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr hp (bSet.pair_congr ha hb)) hc) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · refine le_inf inf_le_left (le_iInf fun i =>
      le_iSup_of_le (p i) (le_iSup_of_le (a i) (le_iSup_of_le (b i) (le_iSup_of_le (c i) ?_))))
    exact le_inf
      (le_inf (((le_inf inf_le_left bSet.bv_refl).trans_eq (coordinateValue_eq r i t T (p i) p ht hT).symm).trans inf_le_right)
        (((le_inf inf_le_left bSet.bv_refl).trans_eq (coordinateValue_eq r i s S (a i) a hs hS).symm).trans inf_le_right))
      (le_inf (le_inf
        (((le_inf inf_le_left bSet.bv_refl).trans_eq (coordinateValue_eq r i x X (b i) b hx hX).symm).trans inf_le_right)
        (((le_inf inf_le_left bSet.bv_refl).trans_eq (coordinateValue_eq r i y Y (c i) c hy hY).symm).trans inf_le_right))
        (inf_le_right.trans (iInf_le _ i)))

set_option maxHeartbeats 1900000 in
private theorem evalValue_eq_lookup {Γ : B} (r : ℕ) (t s x y T S X Y g : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g)
    (ht : Γ ≤ t ∈ᴮ namedIidCarrier r T) (hs : Γ ≤ s ∈ᴮ namedIidCarrier r S)
    (hx : Γ ≤ x ∈ᴮ namedIidCarrier r X) (hy : Γ ≤ y ∈ᴮ namedIidCarrier r Y) :
    Γ ⊓ evalValue r t s x y T S X Y g = Γ ⊓ (splitRow t s x y ∈ᴮ namedSplitProductReadoutGraph r T S X Y g) := by
  obtain ⟨p,hT,hp⟩ := namedIidCylinder_exists_tuple r (fun _ => T) t ht
  obtain ⟨a,hS,ha⟩ := namedIidCylinder_exists_tuple r (fun _ => S) s hs
  obtain ⟨b,hX,hb⟩ := namedIidCylinder_exists_tuple r (fun _ => X) x hx
  obtain ⟨c,hY,hc⟩ := namedIidCylinder_exists_tuple r (fun _ => Y) y hy
  rw [evalValue_coords r t s x y T S X Y g p a b c hp ha hb hc hT hS hX hY]
  let G := namedSplitProductReadoutGraph r T S X Y g
  have hGraph := namedSplitProductReadoutGraph_is_function r T S X Y g hg
  have hKey : Γ ≤ splitKey t s x =ᴮ splitKey (atomicTupleName r p) (atomicTupleName r a) (atomicTupleName r b) :=
    bSet.pair_congr hp (bSet.pair_congr ha hb)
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    exact bSet.mem_congr (bSet.bv_symm (bSet.pair_congr (inf_le_left.trans hKey) (inf_le_left.trans hc))) bSet.bv_refl
      (namedSplitProductReadoutGraph_evaluates r T S X Y g p a b c (inf_le_left.trans hg)
        (fun i => inf_le_right.trans (iInf_le _ i)))
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    choose d hd hApp using fun i => namedFunction_value_exists hg (bSet.prod_mem (hT i) (bSet.prod_mem (hS i) (hX i)))
    let D := Γ ⊓ (splitRow t s x y ∈ᴮ G)
    have hRow : Γ ≤ splitRow (atomicTupleName r p) (atomicTupleName r a) (atomicTupleName r b) (atomicTupleName r d) ∈ᴮ G :=
      namedSplitProductReadoutGraph_evaluates r T S X Y g p a b d hg hApp
    have he : D ≤ y =ᴮ atomicTupleName r d := bSet.eq_of_is_func_of_eq
      (inf_le_left.trans (hGraph.trans (inf_le_left.trans inf_le_left))) (inf_le_left.trans hKey) inf_le_right (inf_le_left.trans hRow)
    have hci : D ≤ c i =ᴮ d i := (bSet.bv_trans (bSet.bv_symm (inf_le_left.trans hc)) he).trans
      (atomicTupleName_component_eq_on r c d i)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hci)) bSet.bv_refl
      (inf_le_left.trans (hApp i))

private def nestedSpace {n : ℕ} (W r X : Tm n) : F n :=
  PaperFormula.instantiate iidNestedCarrierFormula (.cons W (.cons r (.cons X .nil)))

private def productReadoutRowBody : F 15 :=
  let eval : F 15 := PaperFormula.instantiate productEvalFormula
    (.cons (v 9) (.cons (v 7) (.cons (v 6) (.cons (v 5) (.cons (v 4) (.cons (v 10)
      (.cons (v 11) (.cons (v 12) (.cons (v 13) (.cons (v 14) .nil))))))))))
  let row : F 15 := bd_equal (v 8) (pair' (pair' (v 7) (pair' (v 6) (v 5))) (v 4))
  bd_and (bd_and (bd_and (mem' (v 7) (v 3)) (mem' (v 6) (v 2))) (mem' (v 5) (v 1)))
    (bd_and (mem' (v 4) (v 0))
      (bd_and (bd_and (nestedSpace (v 3) (v 9) (v 10)) (nestedSpace (v 2) (v 9) (v 11)))
        (bd_and (bd_and (nestedSpace (v 1) (v 9) (v 12)) (nestedSpace (v 0) (v 9) (v 13)))
          (bd_and eval row))))

private def productReadoutRowFormula : F 7 :=
  bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex productReadoutRowBody)))))))

/-- Arguments are the lifted graph, number of tasks, base target,
training and test carriers, base output carrier, and base graph. -/
def splitIidReadoutFormula : F 7 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate productReadoutRowFormula
      (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7) .nil)))))))))

private def readoutRowValue (r : ℕ) (z T S X Y g : bSet B) : B :=
  ⨆ t : bSet B, ⨆ s : bSet B, ⨆ x : bSet B, ⨆ y : bSet B,
    (((t ∈ᴮ namedIidCarrier r T) ⊓ (s ∈ᴮ namedIidCarrier r S)) ⊓ (x ∈ᴮ namedIidCarrier r X)) ⊓
      ((y ∈ᴮ namedIidCarrier r Y) ⊓
        (evalValue r t s x y T S X Y g ⊓ (z =ᴮ splitRow t s x y)))

set_option maxHeartbeats 1900000 in
private theorem productReadoutRowFormula_value (r : ℕ) (z T S X Y g : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (bSet.of_nat r) (.cons T (.cons S (.cons X (.cons Y (.cons g .nil)))))))
      productReadoutRowFormula .nil = readoutRowValue r z T S X Y g := by
  simp only [productReadoutRowFormula,productReadoutRowBody,nestedSpace,PaperFormula.realize_instantiate,DVec.map,
    iidNestedCarrierFormula_realize_checked,productEvalFormula_value,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_eq,V_exists]
  apply iSup_congr
  intro t
  apply iSup_congr
  intro s
  apply iSup_congr
  intro x
  apply iSup_congr
  intro y
  change (⨆ T' : bSet B, ⨆ S' : bSet B, ⨆ X' : bSet B, ⨆ Y' : bSet B,
    (((t ∈ᴮ T') ⊓ (s ∈ᴮ S')) ⊓ (x ∈ᴮ X')) ⊓ ((y ∈ᴮ Y') ⊓
      ((((T' =ᴮ namedIidCarrier r T) ⊓ (S' =ᴮ namedIidCarrier r S)) ⊓
        (((X' =ᴮ namedIidCarrier r X) ⊓ (Y' =ᴮ namedIidCarrier r Y)) ⊓
          (evalValue r t s x y T S X Y g ⊓ (z =ᴮ splitRow t s x y))))))) = _
  apply le_antisymm
  · apply iSup_le
    intro T'
    apply iSup_le
    intro S'
    apply iSup_le
    intro X'
    apply iSup_le
    intro Y'
    let M := (((t ∈ᴮ T') ⊓ (s ∈ᴮ S')) ⊓ (x ∈ᴮ X'))
    let E := (T' =ᴮ namedIidCarrier r T) ⊓ (S' =ᴮ namedIidCarrier r S)
    let E' := (X' =ᴮ namedIidCarrier r X) ⊓ (Y' =ᴮ namedIidCarrier r Y)
    let C := evalValue r t s x y T S X Y g ⊓ (z =ᴮ splitRow t s x y)
    let D := M ⊓ ((y ∈ᴮ Y') ⊓ (E ⊓ (E' ⊓ C)))
    have hE : D ≤ E := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hE' : D ≤ E' := inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    refine le_inf (le_inf (le_inf ?_ ?_) ?_) (le_inf ?_ (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    · exact bSet.mem_congr bSet.bv_refl (hE.trans inf_le_left) (inf_le_left.trans (inf_le_left.trans inf_le_left))
    · exact bSet.mem_congr bSet.bv_refl (hE.trans inf_le_right) (inf_le_left.trans (inf_le_left.trans inf_le_right))
    · exact bSet.mem_congr bSet.bv_refl (hE'.trans inf_le_left) (inf_le_left.trans inf_le_right)
    · exact bSet.mem_congr bSet.bv_refl (hE'.trans inf_le_right) (inf_le_right.trans inf_le_left)
  · exact le_iSup_of_le (namedIidCarrier r T) (le_iSup_of_le (namedIidCarrier r S)
      (le_iSup_of_le (namedIidCarrier r X) (le_iSup_of_le (namedIidCarrier r Y)
        (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
          (le_inf (le_inf bSet.bv_refl bSet.bv_refl) (le_inf (le_inf bSet.bv_refl bSet.bv_refl)
            (inf_le_right.trans inf_le_right))))))))

set_option maxHeartbeats 1800000 in
private theorem readoutRowValue_eq_mem {Γ : B} (r : ℕ) (z T S X Y g : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g) :
    Γ ⊓ readoutRowValue r z T S X Y g = Γ ⊓ (z ∈ᴮ namedSplitProductReadoutGraph r T S X Y g) := by
  let G := namedSplitProductReadoutGraph r T S X Y g
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    unfold readoutRowValue
    simp only [inf_iSup_eq']
    apply iSup_le
    intro t
    apply iSup_le
    intro s
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    let D := Γ ⊓ ((((t ∈ᴮ namedIidCarrier r T) ⊓ (s ∈ᴮ namedIidCarrier r S)) ⊓ (x ∈ᴮ namedIidCarrier r X)) ⊓
      ((y ∈ᴮ namedIidCarrier r Y) ⊓ (evalValue r t s x y T S X Y g ⊓ (z =ᴮ splitRow t s x y))))
    have hIn : D ≤ (((t ∈ᴮ namedIidCarrier r T) ⊓ (s ∈ᴮ namedIidCarrier r S)) ⊓ (x ∈ᴮ namedIidCarrier r X)) :=
      inf_le_right.trans inf_le_left
    have hOut := (inf_le_right.trans inf_le_right : D ≤ _)
    have h := evalValue_eq_lookup r t s x y T S X Y g (inf_le_left.trans hg)
      (hIn.trans (inf_le_left.trans inf_le_left)) (hIn.trans (inf_le_left.trans inf_le_right))
      (hIn.trans inf_le_right) (hOut.trans inf_le_left)
    exact bSet.mem_congr (bSet.bv_symm (hOut.trans (inf_le_right.trans inf_le_right))) bSet.bv_refl
      (((le_inf le_rfl (hOut.trans (inf_le_right.trans inf_le_left))).trans_eq h).trans inf_le_right)
  · refine le_inf inf_le_left ?_
    let D := Γ ⊓ (z ∈ᴮ G)
    have hTyped := bSet.mem_of_mem_subset
      (inf_le_left.trans ((namedSplitProductReadoutGraph_is_function r T S X Y g hg).trans inf_le_right))
      (inf_le_right : D ≤ z ∈ᴮ G)
    obtain ⟨k,hk,y,hy,he⟩ := bSet.mem_prod_iff₂.mp hTyped
    obtain ⟨t,ht,u,hu,hkEq⟩ := bSet.mem_prod_iff₂.mp hk
    obtain ⟨s,hs,x,hx,huEq⟩ := bSet.mem_prod_iff₂.mp hu
    have heq : D ≤ z =ᴮ splitRow t s x y :=
      bSet.bv_trans he (bSet.pair_congr (bSet.bv_trans hkEq (bSet.pair_congr bSet.bv_refl huEq)) bSet.bv_refl)
    have hr : D ≤ splitRow t s x y ∈ᴮ G := bSet.mem_congr heq bSet.bv_refl inf_le_right
    have h := evalValue_eq_lookup r t s x y T S X Y g (inf_le_left.trans hg) ht hs hx hy
    exact le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le x (le_iSup_of_le y
      (le_inf (le_inf (le_inf ht hs) hx) (le_inf hy (le_inf
        (((le_inf le_rfl hr).trans_eq h.symm).trans inf_le_right) heq))))))

set_option maxHeartbeats 2200000 in
/-- The split IID lifting formula recognizes the exact existing product
readout graph for arbitrary typed base readouts, including both canonical
observation and test label graphs. All graph and tuple names may be mixed. -/
theorem splitIidReadoutFormula_realize_checked {Γ : B} (r : ℕ) (G T S X Y g : bSet B)
    (hg : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (.cons G (.cons (bSet.of_nat r) (.cons T (.cons S (.cons X (.cons Y (.cons g .nil)))))))
      splitIidReadoutFormula .nil = Γ ⊓ (G =ᴮ namedSplitProductReadoutGraph r T S X Y g) := by
  simp only [splitIidReadoutFormula,PaperFormula.realize_instantiate,DVec.map,productReadoutRowFormula_value,
    bd_biimp,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]
  rw [← iidStage_membership_iff_eq]
  have bind (l r' : bSet B → B) (h : ∀ z, Γ ⊓ l z = Γ ⊓ r' z) :
      Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (l z)) ≤
        Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (r' z)) := by
    refine le_inf inf_le_left (le_iInf fun z => ?_)
    have he : Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (l z)) ≤ biimp (z ∈ᴮ G) (l z) :=
      inf_le_right.trans (iInf_le (fun z => biimp (z ∈ᴮ G) (l z)) z)
    refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
    · exact ((le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans (he.trans inf_le_left)) inf_le_right).trans bv_imp_elim)).trans_eq
          (h z)).trans inf_le_right
    · exact (le_inf (inf_le_left.trans (he.trans inf_le_right))
        (((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq (h z).symm).trans inf_le_right)).trans bv_imp_elim
  exact le_antisymm (bind _ _ (fun z => readoutRowValue_eq_mem r z T S X Y g hg))
    (bind _ _ (fun z => (readoutRowValue_eq_mem r z T S X Y g hg).symm))

#print axioms nestedTupleCoordinateFormula_realize_checked
#print axioms splitIidReadoutFormula_realize_checked

end A4CH

