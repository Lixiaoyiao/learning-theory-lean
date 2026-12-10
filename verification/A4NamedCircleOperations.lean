import A4NamedCircleTargets

/-! Addition, subtraction, and finite conditional choices on actual circle names. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem pointReading_exists {I : Type} (z : Name I) :
    ∃ f : Sample I → G, ∃ hf : Measurable f,
      (z ∈ᴮ circleParamSpace I) ≤ z =ᴮ namedCircleParam f hf :=
  exists_circleParamReading le_rfl

private def pointReading {I : Type} (z : Name I) : Sample I → G := (pointReading_exists z).choose

private theorem pointReading_measurable {I : Type} (z : Name I) : Measurable (pointReading z) :=
  (pointReading_exists z).choose_spec.choose

private theorem pointReading_spec {I : Type} (z : Name I) :
    (z ∈ᴮ circleParamSpace I) ≤ z =ᴮ namedCircleParam (pointReading z) (pointReading_measurable z) :=
  (pointReading_exists z).choose_spec.choose_spec

private def circleBinaryName {I : Type} (op : G × G → G) (hOp : Measurable op) (x y : Name I) : Name I :=
  namedCircleParam (fun ω => op (pointReading x ω,pointReading y ω))
    (hOp.comp ((pointReading_measurable x).prodMk (pointReading_measurable y)))

private theorem circleBinaryName_exact {I : Type} (op : G × G → G) (hOp : Measurable op)
    (x y : Name I) (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) {Γ : B I}
    (hx : Γ ≤ x =ᴮ namedCircleParam f hf) (hy : Γ ≤ y =ᴮ namedCircleParam g hg) :
    Γ ≤ circleBinaryName op hOp x y =ᴮ namedCircleParam (fun ω => op (f ω,g ω)) (hOp.comp (hf.prodMk hg)) := by
  have hcX : Γ ≤ x ∈ᴮ circleParamSpace I :=
    bSet.mem_congr (bSet.bv_symm hx) bSet.bv_refl (le_top.trans (namedCircleParam_mem f hf))
  have hcY : Γ ≤ y ∈ᴮ circleParamSpace I :=
    bSet.mem_congr (bSet.bv_symm hy) bSet.bv_refl (le_top.trans (namedCircleParam_mem g hg))
  have hx' := bSet.bv_trans (bSet.bv_symm (hcX.trans (pointReading_spec x))) hx
  have hy' := bSet.bv_trans (bSet.bv_symm (hcY.trans (pointReading_spec y))) hy
  obtain ⟨E,hE,hG⟩ := Γ.property
  have hΓ : (ofSet E hE : B I) = Γ := Subtype.ext hG
  have hxf := namedCircleParam_eq_ae _ _ (pointReading_measurable x) hf hE (hΓ.le.trans hx')
  have hyg := namedCircleParam_eq_ae _ _ (pointReading_measurable y) hg hE (hΓ.le.trans hy')
  rw [← hΓ]
  apply namedCircleParam_congr
  filter_upwards [hxf,hyg] with ω h₁ h₂ hω
  rw [h₁ hω,h₂ hω]

def circleAddName {I : Type} (x y : Name I) : Name I :=
  circleBinaryName (fun p => p.1+p.2) (measurable_fst.add measurable_snd) x y

def circleSubName {I : Type} (x y : Name I) : Name I :=
  circleBinaryName (fun p => p.1-p.2) (measurable_fst.sub measurable_snd) x y

theorem circleAddName_mem {I : Type} (x y : Name I) : (⊤ : B I) ≤ circleAddName x y ∈ᴮ circleParamSpace I :=
  namedCircleParam_mem _ ((pointReading_measurable x).add (pointReading_measurable y))

theorem circleSubName_mem {I : Type} (x y : Name I) : (⊤ : B I) ≤ circleSubName x y ∈ᴮ circleParamSpace I :=
  namedCircleParam_mem _ ((pointReading_measurable x).sub (pointReading_measurable y))

theorem circleAddName_exact {I : Type} (x y : Name I) (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g)
    {Γ : B I} (hx : Γ ≤ x =ᴮ namedCircleParam f hf) (hy : Γ ≤ y =ᴮ namedCircleParam g hg) :
    Γ ≤ circleAddName x y =ᴮ namedCircleParam (fun ω => f ω+g ω) (hf.add hg) :=
  circleBinaryName_exact _ _ _ _ _ _ _ _ hx hy

theorem circleSubName_exact {I : Type} (x y : Name I) (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g)
    {Γ : B I} (hx : Γ ≤ x =ᴮ namedCircleParam f hf) (hy : Γ ≤ y =ᴮ namedCircleParam g hg) :
    Γ ≤ circleSubName x y =ᴮ namedCircleParam (fun ω => f ω-g ω) (hf.sub hg) :=
  circleBinaryName_exact _ _ _ _ _ _ _ _ hx hy

theorem circleSubName_congr_left {I : Type} {x y z : Name I} {Γ : B I}
    (he : Γ ≤ x =ᴮ y) (hy : Γ ≤ y ∈ᴮ circleParamSpace I) (hz : Γ ≤ z ∈ᴮ circleParamSpace I) :
    Γ ≤ circleSubName x z =ᴮ circleSubName y z := by
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hy
  obtain ⟨g,hg,hG⟩ := exists_circleParamReading hz
  exact bSet.bv_trans (circleSubName_exact x z f g hf hg (bSet.bv_trans he hF) hG)
    (bSet.bv_symm (circleSubName_exact y z f g hf hg hF hG))

theorem circleAddName_congr_left {I : Type} {x y z : Name I} {Γ : B I}
    (he : Γ ≤ x =ᴮ y) (hy : Γ ≤ y ∈ᴮ circleParamSpace I) (hz : Γ ≤ z ∈ᴮ circleParamSpace I) :
    Γ ≤ circleAddName x z =ᴮ circleAddName y z := by
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hy
  obtain ⟨g,hg,hG⟩ := exists_circleParamReading hz
  exact bSet.bv_trans (circleAddName_exact x z f g hf hg (bSet.bv_trans he hF) hG)
    (bSet.bv_symm (circleAddName_exact y z f g hf hg hF hG))

theorem circleSubName_add_cancel {I : Type} {Γ : B I} {x p : Name I}
    (hx : Γ ≤ x ∈ᴮ circleParamSpace I) (hp : Γ ≤ p ∈ᴮ circleParamSpace I) :
    Γ ≤ circleSubName (circleAddName x p) x =ᴮ p := by
  obtain ⟨f,hf,hX⟩ := exists_circleParamReading hx
  obtain ⟨g,hg,hP⟩ := exists_circleParamReading hp
  have hA := circleAddName_exact x p f g hf hg hX hP
  have hS := circleSubName_exact (circleAddName x p) x (fun ω => f ω+g ω) f (hf.add hg) hf hA hX
  have hFun : (⊤ : B I) ≤ namedCircleParam (fun ω => f ω + g ω - f ω) ((hf.add hg).sub hf) =ᴮ namedCircleParam g hg := by
    rw [← ofSet_univ]
    apply namedCircleParam_congr
    exact ae_of_all _ (fun ω _ => add_sub_cancel_left (f ω) (g ω))
  exact bSet.bv_trans hS (bSet.bv_trans (le_top.trans hFun) (bSet.bv_symm hP))

theorem circleAddName_right_cancel {I : Type} {Γ : B I} {x y p : Name I}
    (hx : Γ ≤ x ∈ᴮ circleParamSpace I) (hy : Γ ≤ y ∈ᴮ circleParamSpace I) (hp : Γ ≤ p ∈ᴮ circleParamSpace I)
    (he : Γ ≤ circleAddName x p =ᴮ circleAddName y p) : Γ ≤ x =ᴮ y := by
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hx
  obtain ⟨g,hg,hG⟩ := exists_circleParamReading hy
  obtain ⟨s,hs,hS⟩ := exists_circleParamReading hp
  have hx' := circleAddName_exact x p f s hf hs hF hS
  have hy' := circleAddName_exact y p g s hg hs hG hS
  have hEq := bSet.bv_trans (bSet.bv_symm hx') (bSet.bv_trans he hy')
  obtain ⟨E,hE,hRep⟩ := Γ.property
  have hΓ : (ofSet E hE : B I) = Γ := Subtype.ext hRep
  have hAE := namedCircleParam_eq_ae _ _ (hf.add hs) (hg.add hs) hE (hΓ.le.trans hEq)
  have hFG : Γ ≤ namedCircleParam f hf =ᴮ namedCircleParam g hg := by
    rw [← hΓ]
    apply namedCircleParam_congr
    filter_upwards [hAE] with ω h hω
    exact add_right_cancel (h hω)
  exact bSet.bv_trans hF (bSet.bv_trans hFG (bSet.bv_symm hG))

/-- Mix two outputs along an actual Boolean decision. -/
def chooseCircleName {I : Type} (b : B I) (yes no : Name I) : Name I :=
  bSet.mixture (bSet.bool_map b bᶜ) (bSet.bool_map yes no)

theorem chooseCircleName_true {I : Type} (b : B I) (yes no : Name I) : b ≤ chooseCircleName b yes no =ᴮ yes := by
  exact (bSet.mixing_lemma_two_term b bᶜ inf_compl_eq_bot yes no).1

theorem chooseCircleName_false {I : Type} (b : B I) (yes no : Name I) : bᶜ ≤ chooseCircleName b yes no =ᴮ no := by
  exact (bSet.mixing_lemma_two_term b bᶜ inf_compl_eq_bot yes no).2

#print axioms circleSubName_add_cancel
#print axioms circleAddName_right_cancel
#print axioms chooseCircleName_true

end A4MarkedCircle
