import A4NullCoverCodes
import LeanPapers.DirectSums.Risk.EnumeratedBinaryCover

/-! Measurable representations of named real sequences. -/

open LeanPapers.DirectSums.Risk
open Set MeasureTheory MeasurableEventGerm Lattice
open scoped bSet Flypitch

noncomputable section

private abbrev Name (I : Type) := bSet (RandomRealProbabilityAlgebra I)

theorem exists_reading_of_name {I : Type} (real : Name I) :
    ∃ f : (I → ℕ → Bool) → ℕ → Bool, ∃ hf : Measurable f,
      ReadsBinaryValues f hf (fun n => bSet.of_nat n ∈ᴮ real) := by
  classical
  have h (n : ℕ) : ∃ A : Set (I → ℕ → Bool), ∃ hA : MeasurableSet A,
      (ofSet A hA : RandomRealProbabilityAlgebra I) = (bSet.of_nat n ∈ᴮ real) := by
    obtain ⟨A,hA,he⟩ := (bSet.of_nat n ∈ᴮ real).property
    exact ⟨A,hA,Subtype.ext he⟩
  choose A hA he using h
  let f (ω : I → ℕ → Bool) (k : ℕ) : Bool := decide (ω ∈ A k)
  have hf : Measurable f := measurable_pi_iff.mpr fun k => Measurable.ite (hA k) measurable_const measurable_const
  refine ⟨f,hf,fun k => ?_⟩
  have hSet : {ω | f ω k = true} = A k := by
    ext ω
    simp [f]
  exact (ofSet_congr hSet _ _).trans (he k)

def measurableBinaryName {I : Type} (f : (I → ℕ → Bool) → ℕ → Bool) (hf : Measurable f) : Name I :=
  bSet.set_of_indicator (u := bSet.omega) (fun n =>
    ofSet {ω | f ω n.down = true}
      ((measurableSet_singleton true).preimage ((measurable_pi_apply n.down).comp hf)))

theorem measurableBinaryName_reads {I : Type} (f : (I → ℕ → Bool) → ℕ → Bool) (hf : Measurable f) :
    ReadsBinaryValues f hf (fun n => bSet.of_nat n ∈ᴮ measurableBinaryName f hf) := by
  intro n
  let bits (k : ℕ) : RandomRealProbabilityAlgebra I := ofSet {ω | f ω k = true}
    ((measurableSet_singleton true).preimage ((measurable_pi_apply k).comp hf))
  change bits n = (bSet.of_nat n ∈ᴮ measurableBinaryName f hf)
  rw [bSet.mem_unfold]
  change bits n = ⨆ j : ULift ℕ, bits j.down ⊓ (bSet.of_nat n =ᴮ (bSet.of_nat j.down : Name I))
  apply le_antisymm
  · exact le_iSup_of_le (ULift.up n) (le_inf le_rfl bSet.bv_refl)
  · apply iSup_le
    intro j
    by_cases hj : j.down = n
    · rw [hj]
      exact inf_le_left
    · rw [bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj (Ne.symm hj)),inf_bot_eq]
      exact bot_le

private theorem sequence_code_name {I : Type} (names : ℕ → Name I)
    (encode : (ℕ → ℕ → Bool) → ℕ → Bool) (hMeas : Measurable encode)
    (hValid : ∀ xs, BinaryCoverValid (encode xs))
    (hCover : ∀ xs n, xs n ∈ binaryCoveredSet (encode xs)) :
    ∃ c : Name I, (⊤ : RandomRealProbabilityAlgebra I) ≤ randomNullCodeValid c ∧
      ∀ n, (⊤ : RandomRealProbabilityAlgebra I) ≤ randomNullCodeCovers c (names n) := by
  choose value hValue hRead using fun n => exists_reading_of_name (names n)
  let code (ω : I → ℕ → Bool) : ℕ → Bool := encode (fun n => value n ω)
  have hCode : Measurable code := hMeas.comp (measurable_pi_iff.mpr hValue)
  let c := measurableBinaryName code hCode
  have hc := measurableBinaryName_reads code hCode
  refine ⟨c,?_,fun n => ?_⟩
  · have h := ofSet_binaryCoverValidValue code hCode hc
    have he : code ⁻¹' {a | BinaryCoverValid a} = univ := eq_univ_of_forall fun ω => hValid _
    exact (ofSet_univ.symm.trans ((ofSet_congr he _ MeasurableSet.univ).symm.trans h)).le
  · have h := ofSet_binaryCoveredValue code (value n) hCode (hValue n) hc (hRead n)
    have he : {ω | value n ω ∈ binaryCoveredSet (code ω)} = univ := eq_univ_of_forall fun ω => hCover _ n
    exact (ofSet_univ.symm.trans ((ofSet_congr he _ MeasurableSet.univ).symm.trans h)).le

private theorem named_surjection_coded_null {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    (T f : Name I) (hf : Γ ≤ bSet.is_surj_onto bSet.omega T f)
    (encode : (ℕ → ℕ → Bool) → ℕ → Bool) (hMeas : Measurable encode)
    (hValid : ∀ xs, BinaryCoverValid (encode xs))
    (hCover : ∀ xs n, xs n ∈ binaryCoveredSet (encode xs)) :
    Γ ≤ ⨆ c : Name I, randomNullCodeValid c ⊓
      (⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z) := by
  have hTotal := bSet.is_total_of_is_func' (hf.trans inf_le_left)
  have hFunc : Γ ≤ bSet.is_func f := hf.trans (inf_le_left.trans inf_le_left)
  let result (n : ℕ) (w : Name I) := bSet.pair (bSet.of_nat n) w ∈ᴮ f
  have hPick (n : ℕ) : ∃ w : Name I, Γ ≤ (w ∈ᴮ T) ⊓ result n w := by
    have hi := hTotal.trans (iInf_le _ (bSet.of_nat n))
    have hex := (le_inf hi bSet.of_nat_mem_omega).trans bv_imp_elim
    exact bSet.exists_convert hex (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose selected hSel using hPick
  obtain ⟨c,hCode,hCovered⟩ := sequence_code_name selected encode hMeas hValid hCover
  refine le_iSup_of_le c (le_inf (le_top.trans hCode) ?_)
  apply le_iInf
  intro z
  rw [← deduction]
  have hRange : Γ ⊓ (z ∈ᴮ T) ≤ ⨆ i : Name I, (i ∈ᴮ bSet.omega) ⊓ (bSet.pair i z ∈ᴮ f) := by
    have hi := (hf.trans inf_le_right).trans (iInf_le _ z)
    exact (le_inf (inf_le_left.trans hi) inf_le_right).trans bv_imp_elim
  rw [← bSet.bounded_exists (v := bSet.omega) (ϕ := fun i => bSet.pair i z ∈ᴮ f)
    (h_congr := bSet.B_ext_pair_mem_left)] at hRange
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hRange
  calc Γ ⊓ (z ∈ᴮ T) ≤ Γ ⊓ (⨆ n : ULift ℕ, result n.down z) := le_inf inf_le_left hRange
    _ = ⨆ n : ULift ℕ, Γ ⊓ result n.down z := inf_iSup_eq'
    _ ≤ randomNullCodeCovers c z := by
      apply iSup_le
      intro n
      have he : Γ ⊓ result n.down z ≤ selected n.down =ᴮ z :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans hFunc) bSet.bv_refl
          (inf_le_left.trans ((hSel n.down).trans inf_le_right)) inf_le_right
      exact (le_inf he (le_top.trans (hCovered n.down))).trans
        (randomNullCodeCovers_real_congr c (selected n.down) z)

/-- Any named set admitting a surjection from the model's natural numbers is
covered by a valid code, with the same Boolean value of truth or stronger. -/
theorem randomModel_enumerable_coded_null {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    (T : Name I) (h : Γ ≤ bSet.surjects_onto bSet.omega T) :
    Γ ≤ ⨆ c : Name I, randomNullCodeValid c ⊓
      (⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z) := by
  refine h.trans (iSup_le fun f => ?_)
  exact named_surjection_coded_null T f le_rfl enumeratedBinaryCover measurable_enumeratedBinaryCover
    enumeratedBinaryCover_valid (fun xs n => enumeratedBinaryCover_contains xs ⟨n,rfl⟩)

/-- A named countable set, including the empty case, is covered by a valid code. -/
theorem randomModel_countable_coded_null {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    (T : Name I) (h : Γ ≤ bSet.injects_into T bSet.omega) :
    Γ ≤ ⨆ c : Name I, randomNullCodeValid c ⊓
      (⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z) := by
  let E := bSet.exists_mem T
  have hJoin : Γ = (Γ ⊓ E) ⊔ (Γ ⊓ Eᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  apply hJoin.le.trans
  apply sup_le
  · apply randomModel_enumerable_coded_null T
    exact bSet.surjects_onto_of_injects_into' (inf_le_left.trans h) inf_le_right
  · obtain ⟨c,hValid,_⟩ := sequence_code_name (fun _ => (∅ : Name I)) enumeratedBinaryCover
      measurable_enumeratedBinaryCover enumeratedBinaryCover_valid
      (fun xs n => enumeratedBinaryCover_contains xs ⟨n,rfl⟩)
    refine le_iSup_of_le c (le_inf (le_top.trans hValid) (le_iInf fun z => ?_))
    rw [← deduction]
    have hBot : Γ ⊓ Eᶜ ⊓ (z ∈ᴮ T) ≤ Eᶜ ⊓ E :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (le_iSup (fun w => w ∈ᴮ T) z))
    rw [compl_inf_eq_bot] at hBot
    exact hBot.trans bot_le

#print axioms randomModel_enumerable_coded_null
#print axioms randomModel_countable_coded_null

end
