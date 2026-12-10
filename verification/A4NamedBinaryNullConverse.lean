import A4NamedBinaryNullRegularSections

/-! Zero-probability binary section names have an actual measurable cylinder
cover name. The cover contains every section point, including points given
by arbitrary dependent measurable readings. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4Probability

private abbrev Coin := fairBinaryRealMeasure

private def shortOverlappingWords (w : List Bool) : Set (List Bool) :=
  {v | v.length < w.length ∧ (binaryWordCylinder w ∩ binaryWordCylinder v).Nonempty}

private def minimalWords (U : Set BinaryStream) : Set (List Bool) :=
  {w | binaryWordCylinder w ⊆ U ∧ ∀ v ∈ shortOverlappingWords w, ¬ binaryWordCylinder v ⊆ U}

private theorem measurable_minimalWord {Ω : Type*} [MeasurableSpace Ω] {O : Set (Ω × BinaryStream)}
    (hO : MeasurableOpenSections O) (w : List Bool) : MeasurableSet {ω | w ∈ minimalWords (BinarySection O ω)} := by
  have he : {ω | w ∈ minimalWords (BinarySection O ω)} =
      {ω | binaryWordCylinder w ⊆ BinarySection O ω} ∩
        ⋂ v : shortOverlappingWords w, {ω | binaryWordCylinder v.val ⊆ BinarySection O ω}ᶜ := by
    ext ω
    simp only [minimalWords,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff,Subtype.forall]
  rw [he]
  exact (hO.measurable_cylinder w).inter (MeasurableSet.iInter fun v => (hO.measurable_cylinder v.val).compl)

private theorem wordAt_eq_of_shorter {x y : BinaryStream} {m n : ℕ} (h : m ≤ n)
    (hy : y ∈ binaryWordCylinder (wordAt x n)) : wordAt x m = wordAt y m := by
  apply List.ext_get (by simp only [wordAt_length])
  intro i hi _
  have him : i < m := by simpa only [wordAt_length] using hi
  simp only [wordAt,List.get_eq_getElem,List.getElem_ofFn]
  exact ((mem_wordAt.mp hy) ⟨i,him.trans_le h⟩).symm

private theorem minimalWords_cover {U : Set BinaryStream} (hU : IsOpen U) (x : BinaryStream) (hx : x ∈ U) :
    ∃ w ∈ minimalWords U, x ∈ binaryWordCylinder w := by
  obtain ⟨p,hp,hS⟩ := open_binaryWord_basis hU x hx
  have h : ∃ m, binaryWordCylinder (wordAt x m) ⊆ U := ⟨p.length,(wordAt_of_mem hp) ▸ hS⟩
  let n := Nat.find h
  let w := wordAt x n
  refine ⟨w,⟨Nat.find_spec h,?_⟩,mem_wordAt.mpr (fun _ => rfl)⟩
  rintro v ⟨hv,⟨y,hy,hyv⟩⟩ hV
  have hvn : v.length < n := by simpa only [w,wordAt_length] using hv
  have hEq : v = wordAt x v.length := (wordAt_of_mem hyv).trans
    (wordAt_eq_of_shorter hvn.le hy).symm
  exact (Nat.find_min h hvn) (hEq ▸ hV)

private theorem minimalWords_pairwiseDisjoint (U : Set BinaryStream) :
    Set.PairwiseDisjoint (minimalWords U) binaryWordCylinder := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro x hax hbx
  have hl : a.length ≠ b.length := by
    intro he
    exact hab ((wordAt_of_mem hax).trans (he ▸ (wordAt_of_mem hbx).symm))
  rcases lt_or_gt_of_ne hl with h | h
  · exact hb.2 a ⟨h,⟨x,hbx,hax⟩⟩ ha.1
  · exact ha.2 b ⟨h,⟨x,hax,hbx⟩⟩ hb.1

private theorem minimalWords_cost {U : Set BinaryStream} (F : Finset (List Bool))
    (hF : (↑F : Set (List Bool)) ⊆ minimalWords U) : binaryCoverCost F ≤ Coin U := by
  have hd : Set.PairwiseDisjoint (↑F : Set (List Bool)) binaryWordCylinder :=
    fun _ ha _ hb hab => minimalWords_pairwiseDisjoint U (hF ha) (hF hb) hab
  have hMass := measure_biUnion_finset (μ := Coin) hd (fun p _ => measurableSet_binaryWordCylinder p)
  simp_rw [fairBinaryRealMeasure_wordCylinder] at hMass
  unfold binaryCoverCost
  rw [← hMass]
  exact measure_mono (iUnion₂_subset fun p hp => (hF hp).1)

/-- Choose covers measurably. Every section point is covered, and the code
is valid at every sample whose section has zero measure. -/
theorem exists_measurableBinaryNullCover {I : Type} (E : SectionData I) :
    ∃ c : (I → BinaryStream) → BinaryStream, Measurable c ∧
      (∀ ω, Coin (BinarySection E.val ω) = 0 → BinaryCoverValid (c ω)) ∧
      ∀ ω, BinarySection E.val ω ⊆ binaryCoveredSet (c ω) := by
  let ε (k : ℕ) := (1/2 : ℝ≥0∞)^k
  have hε (k : ℕ) : 0 < ε k := ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) _
  choose O K hO hK hKSub hOSup hErr using fun k => (regularBinarySections_of_measurable E) (ε k) (hε k)
  let P (ω : I → BinaryStream) (k : ℕ) (p : List Bool) := p ∈ minimalWords (BinarySection (O k) ω)
  let bit (ω : I → BinaryStream) (n : ℕ) := ∃ k p, binaryCoverBitIndex k p = n ∧ P ω k p
  let c (ω : I → BinaryStream) (n : ℕ) : Bool := decide (bit ω n)
  have hActive (ω : I → BinaryStream) (k : ℕ) (p : List Bool) : binaryCoverActive (c ω) k p ↔ P ω k p := by
    change decide (bit ω (binaryCoverBitIndex k p)) = true ↔ P ω k p
    simp only [decide_eq_true_eq,bit]
    constructor
    · rintro ⟨j,q,h,hP⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (binaryCoverBitIndex_injective h)
      exact hP
    · exact fun h => ⟨k,p,rfl,h⟩
  have hBit (n : ℕ) : MeasurableSet {ω | bit ω n} := by
    have he : {ω | bit ω n} = ⋃ p : {p : ℕ × List Bool // binaryCoverBitIndex p.1 p.2 = n},
        {ω | P ω p.val.1 p.val.2} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,bit,Subtype.exists,Prod.exists]
      exact ⟨fun ⟨k,p,h,hP⟩ => ⟨k,p,h,hP⟩,fun ⟨k,p,h,hP⟩ => ⟨k,p,h,hP⟩⟩
    rw [he]
    exact MeasurableSet.iUnion (fun p => measurable_minimalWord (hO p.val.1) p.val.2)
  have hc : Measurable c := by
    refine measurable_pi_iff.mpr fun n => ?_
    exact Measurable.ite (hBit n) measurable_const measurable_const
  refine ⟨c,hc,fun ω hZero => ?_,fun ω x hx => ?_⟩
  · intro k F hOver hAll
    have hCover : (↑F : Set (List Bool)) ⊆ minimalWords (BinarySection (O k) ω) :=
      fun p hp => (hActive ω k p).mp (hAll p hp)
    have hBound : Coin (BinarySection (O k) ω) ≤ ε k := by
      calc
        _ ≤ Coin (BinarySection (O k) ω \ BinarySection E.val ω) + Coin (BinarySection E.val ω) :=
          (measure_mono (fun x hx => by
            by_cases h : x ∈ BinarySection E.val ω
            · exact Or.inr h
            · exact Or.inl ⟨hx,h⟩)).trans (measure_union_le _ _)
        _ ≤ _ := by rw [hZero,add_zero]; exact (hErr k ω).1
    exact hOver.not_ge ((minimalWords_cost F hCover).trans hBound)
  · apply mem_iInter.mpr
    intro k
    obtain ⟨p,hp,hxp⟩ := minimalWords_cover ((hO k).open_section ω) x (hOSup k hx)
    exact ⟨p,(hActive ω k p).mpr hp,hxp⟩

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- A measurable binary section with zero named probability is covered by
a valid named cylinder code on the same Boolean condition. -/
theorem namedBinarySection_codedNull_of_probability_zero {I : Type} {Γ : B I} (E : SectionData I)
    (hZero : Γ ≤ namedBinarySectionProbability E.val E.property =ᴮ
      measurableRationalCutName (fun _ : I → BinaryStream => (0 : ℝ)) measurable_const) :
    Γ ≤ randomCodedNull (namedBinarySection E.val E.property) := by
  let p (ω : I → BinaryStream) := Coin.real (BinarySection E.val ω)
  have hp : Measurable p := (measurable_measure_prodMk_left E.property).ennreal_toReal
  have hP : Γ ≤ (ofSet {ω | p ω = 0} (measurableSet_eq_fun hp measurable_const) : B I) :=
    hZero.trans (measurableRationalCutName_eq_le p (fun _ => 0) hp measurable_const)
  obtain ⟨A,hA,he⟩ := Γ.property
  have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext he
  have hAE := (ofSet_le_iff _ _).mp (hΓ.le.trans hP)
  have hMass : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → Coin (BinarySection E.val ω) = 0 := by
    filter_upwards [hAE] with ω hω ha
    exact ((ENNReal.toReal_eq_zero_iff _).mp (hω ha)).resolve_right (measure_ne_top Coin _)
  obtain ⟨c,hc,hValid,hCovers⟩ := exists_measurableBinaryNullCover E
  let C := measurableBinaryName c hc
  have hRead := measurableBinaryName_reads c hc
  have hValid' : Γ ≤ randomNullCodeValid C := by
    rw [← hΓ]
    have hValue := ofSet_binaryCoverValidValue c hc hRead
    apply LE.le.trans_eq _ hValue
    exact (ofSet_le_iff _ _).mpr (hMass.mono (fun ω h hA => hValid ω (h hA)))
  refine le_iSup_of_le C (le_inf hValid' (le_iInf fun z => ?_))
  rw [← deduction]
  let read := (exists_reading_of_name z).choose
  have hm : Measurable read := (exists_reading_of_name z).choose_spec.choose
  have hr := (exists_reading_of_name z).choose_spec.choose_spec
  let T := (fun ω => (ω,read ω)) ⁻¹' E.val
  have hT : MeasurableSet T := E.property.preimage (measurable_id.prodMk hm)
  have hz : (z ∈ᴮ namedBinarySection E.val E.property) = (z ∈ᴮ binaryCarrier I) ⊓ (ofSet T hT : B I) :=
    namedBinarySection_mem E.val E.property z
  have hIncl : (ofSet T hT : B I) ≤ randomNullCodeCovers C z := by
    have he := ofSet_binaryCoveredValue c read hc hm hRead hr
    exact ((ofSet_le_iff _ _).mpr (ae_of_all _ (fun ω hω => hCovers ω hω))).trans_eq he
  exact ((inf_le_right.trans hz.le).trans inf_le_right).trans hIncl

#print axioms exists_measurableBinaryNullCover
#print axioms namedBinarySection_codedNull_of_probability_zero

end A4Probability
