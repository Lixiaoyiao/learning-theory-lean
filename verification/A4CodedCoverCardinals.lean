import A4RandomModel

/-! Cardinal calculations for names of null covers in the random Boolean model. -/

open LeanPapers.DirectSums.Risk
open Set Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

private abbrev RandomName (I : Type) := bSet (RandomRealProbabilityAlgebra I)

/-- Boolean value of a cover by valid codes listed by a named function
with domain the checked set `x`. All quantifiers here range over names. -/
def namedCodeCover {I : Type} (x : PSet) (f : RandomName I)
    (valid : RandomName I → RandomRealProbabilityAlgebra I)
    (covers : RandomName I → RandomName I → RandomRealProbabilityAlgebra I)
    (space : RandomName I := bSet.bv_powerset bSet.omega) :
    RandomRealProbabilityAlgebra I :=
  bSet.is_func f ⊓
    (⨅ i : RandomName I, (i ∈ᴮ bSet.check x) ⟹ ⨆ c : RandomName I, (bSet.pair i c ∈ᴮ f) ⊓ valid c) ⊓
    (⨅ z : RandomName I, (z ∈ᴮ space) ⟹
      ⨆ i : RandomName I, (i ∈ᴮ bSet.check x) ⊓ ⨆ c : RandomName I, (bSet.pair i c ∈ᴮ f) ⊓ covers c z)

theorem countable_supports_have_fresh {I J : Type}
    (hCount : #J < #I) (hI : (ℵ₀ : Cardinal) < #I)
    (S : J → Set I) (hS : ∀ j, (S j).Countable) : ∃ i : I, ∀ j, i ∉ S j := by
  have hSmall (j : J) : #(S j) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (hS j)
  have hle : #(⋃ j, S j) ≤ max #J ℵ₀ := calc
    _ ≤ Cardinal.sum (fun j : J => #(S j)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : J => ℵ₀) := Cardinal.sum_le_sum _ _ hSmall
    _ = #J * ℵ₀ := Cardinal.sum_const' J ℵ₀
    _ ≤ max #J ℵ₀ * ℵ₀ := mul_le_mul_left (le_max_left _ _) _
    _ = _ := Cardinal.mul_aleph0_eq (le_max_right _ _)
  have hn : (⋃ j, S j) ≠ univ := by
    intro h
    rw [h,Cardinal.mk_univ] at hle
    exact (not_le_of_gt (max_lt hCount hI)) hle
  obtain ⟨i,hi⟩ := Set.nonempty_compl.mpr hn
  exact ⟨i,fun j hj => hi (mem_iUnion.mpr ⟨j,hj⟩)⟩

/-- A valid code cannot cover all members of a fixed uncountable
coordinate subfamily. This is a Boolean-valued statement, at every condition. -/
theorem randomModel_uncountable_subfamily_not_null {I : Type}
    (valid : RandomName I → RandomRealProbabilityAlgebra I)
    (covers : RandomName I → RandomName I → RandomRealProbabilityAlgebra I)
    (hFresh : ∀ c, ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, valid c ⊓ covers c (randomRealName j) = ⊥)
    (T : Set I) (hT : ¬ T.Countable) (c : RandomName I) :
    valid c ⊓ (⨅ i : T, covers c (randomRealName i.val)) = ⊥ := by
  obtain ⟨S,hS,havoid⟩ := hFresh c
  have hSub : ¬ T ⊆ S := fun h => hT (hS.mono h)
  obtain ⟨i,hiT,hiS⟩ := Set.not_subset.mp hSub
  exact le_antisymm ((inf_le_inf_left _ (iInf_le _ (⟨i,hiT⟩ : T))).trans (havoid i hiS).le) bot_le

/-- No checked family smaller than the coordinate set covers an internal
space by codes that miss a fresh coordinate point. -/
theorem randomModel_named_small_coverOn_bot {I : Type} (x : PSet) (f space : RandomName I)
    (point : I → RandomName I) (hPoint : ∀ j, (⊤ : RandomRealProbabilityAlgebra I) ≤ point j ∈ᴮ space)
    (valid : RandomName I → RandomRealProbabilityAlgebra I)
    (covers : RandomName I → RandomName I → RandomRealProbabilityAlgebra I)
    (hExtValid : bSet.B_ext valid) (hExtCover : ∀ z, bSet.B_ext (fun c => covers c z))
    (hFresh : ∀ c, ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, valid c ⊓ covers c (point j) = ⊥)
    (hSmall : #x.Type < #I) (hI : (ℵ₀ : Cardinal) < #I) : namedCodeCover x f valid covers space = ⊥ := by
  let X := (bSet.check x : RandomName I)
  let Γ := namedCodeCover x f valid covers space
  let result (i c : RandomName I) := bSet.pair i c ∈ᴮ f
  have hF : Γ ≤ bSet.is_func f := inf_le_left.trans inf_le_left
  have hT : Γ ≤ ⨅ i : RandomName I, (i ∈ᴮ X) ⟹ ⨆ c : RandomName I, result i c ⊓ valid c :=
    inf_le_left.trans inf_le_right
  have hAt (j : X.type) : ∃ c : RandomName I, Γ ≤ result (X.func j) c ⊓ valid c := by
    have hi : Γ ≤ X.func j ∈ᴮ X := by
      apply bSet.mem_mk''
      change Γ ≤ (bSet.check x : RandomName I).bval j
      rw [bSet.check_bval_top]
      exact le_top
    have ht := (le_inf (hT.trans (iInf_le _ (X.func j))) hi).trans bv_imp_elim
    exact bSet.exists_convert ht (bSet.B_ext_inf bSet.B_ext_pair_mem_right hExtValid)
  choose code hcode using hAt
  choose S hS hAvoid using fun j => hFresh (code j)
  have hIdx : #X.type = #x.Type := congrArg Cardinal.mk bSet.check_type'
  obtain ⟨j,hOutside⟩ := countable_supports_have_fresh (hIdx.symm ▸ hSmall) hI S hS
  let z := point j
  have hz : Γ ≤ z ∈ᴮ space := le_top.trans (hPoint j)
  let P (i : RandomName I) := ⨆ c : RandomName I, result i c ⊓ covers c z
  have hPCover : Γ ≤ ⨆ i : RandomName I, (i ∈ᴮ X) ⊓ P i := by
    have h : Γ ≤ ⨅ u : RandomName I, (u ∈ᴮ space) ⟹
        ⨆ i : RandomName I, (i ∈ᴮ X) ⊓ ⨆ c : RandomName I, result i c ⊓ covers c u := inf_le_right
    exact (le_inf (h.trans (iInf_le _ z)) hz).trans bv_imp_elim
  have hPExt : bSet.B_ext P :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const)
  have hIndexed : Γ ≤ ⨆ i : X.type, P (X.func i) := by
    rw [← bSet.bounded_exists (v := X) (ϕ := P) (h_congr := hPExt)] at hPCover
    change Γ ≤ ⨆ i : (bSet.check x : RandomName I).type,
      (bSet.check x : RandomName I).bval i ⊓ P ((bSet.check x : RandomName I).func i) at hPCover
    simpa only [bSet.check_bval_top,top_inf_eq] using hPCover
  have hTerm (i : X.type) (c : RandomName I) : Γ ⊓ (result (X.func i) c ⊓ covers c z) ≤ ⊥ := by
    let q := Γ ⊓ (result (X.func i) c ⊓ covers c z)
    have hmem₁ : q ≤ result (X.func i) c := inf_le_right.trans inf_le_left
    have hmem₂ : q ≤ result (X.func i) (code i) := inf_le_left.trans ((hcode i).trans inf_le_left)
    have he : q ≤ c =ᴮ code i :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hF) bSet.bv_refl hmem₁ hmem₂
    have hc : q ≤ covers (code i) z :=
      (le_inf he (inf_le_right.trans inf_le_right)).trans (hExtCover z c (code i))
    have hv : q ≤ valid (code i) := inf_le_left.trans ((hcode i).trans inf_le_right)
    exact (le_inf hv hc).trans (hAvoid i j (hOutside i)).le
  have hMeet : Γ ⊓ (⨆ i : X.type, P (X.func i)) ≤ ⊥ := by
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    unfold P
    rw [inf_iSup_eq']
    exact iSup_le (hTerm i)
  exact le_antisymm ((le_inf le_rfl hIndexed).trans hMeet) bot_le

/-- The checked small-cover bound for the binary reals. -/
theorem randomModel_named_small_cover_bot {I : Type} (x : PSet) (f : RandomName I)
    (valid : RandomName I → RandomRealProbabilityAlgebra I)
    (covers : RandomName I → RandomName I → RandomRealProbabilityAlgebra I)
    (hExtValid : bSet.B_ext valid) (hExtCover : ∀ z, bSet.B_ext (fun c => covers c z))
    (hFresh : ∀ c, ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, valid c ⊓ covers c (randomRealName j) = ⊥)
    (hSmall : #x.Type < #I) (hI : (ℵ₀ : Cardinal) < #I) : namedCodeCover x f valid covers = ⊥ :=
  randomModel_named_small_coverOn_bot x f (bSet.bv_powerset bSet.omega) randomRealName
    (fun j => bSet.bv_powerset_spec.mp (randomRealName_subset_omega j))
    valid covers hExtValid hExtCover hFresh hSmall hI

#print axioms randomModel_uncountable_subfamily_not_null
#print axioms randomModel_named_small_cover_bot
#print axioms randomModel_named_small_coverOn_bot
