import A4RationalCoverBudget

/-! Every named Dedekind cut lies in arbitrarily short rational intervals. -/

open LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4RationalCovers

private abbrev Alg (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem crossing_le_succ {B : Type*} [CompleteBooleanAlgebra B] (P : ℕ → B) (m : ℕ) :
    P 0 ⊓ (P m)ᶜ ≤ ⨆ j : Fin m, P j.val ⊓ (P (j.val+1))ᶜ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x := P 0 ⊓ (P (m+1))ᶜ
    have hSplit : x = (x ⊓ P m) ⊔ (x ⊓ (P m)ᶜ) := by
      rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change x ≤ _
    rw [hSplit]
    apply sup_le
    · exact le_iSup_of_le (Fin.last m) (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    · refine ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans ih).trans ?_
      exact iSup_le (fun j => le_iSup_of_le j.castSucc le_rfl)

private theorem checkedRational_mem {I : Type} (q : ℚ) :
    (rationalNameTag q ∈ᴮ rationalNameCarrier I) = ⊤ :=
  le_antisymm le_top (bSet.mem_mk' (rationalNameCarrier I) q)

/-- Comparing endpoint names with a checked rational pair of bounded length. -/
def rationalIntervalLengthValue {I : Type} (ε : ℚ) (a b : Name I) : Alg I :=
  ⨆ p : {p : ℚ × ℚ // p.2 - p.1 ≤ ε},
    (a =ᴮ rationalNameTag p.val.1) ⊓ (b =ᴮ rationalNameTag p.val.2)

private theorem smallIntervals_of_ground_window {I : Type} (C : Name I)
    (a b ε : ℚ) (hab : a < b) (hε : 0 < ε) :
    (rationalNameTag a ∈ᴮ C) ⊓ (rationalNameTag b ∈ᴮ C)ᶜ ≤
      ⨆ p : {p : ℚ × ℚ // p.2 - p.1 ≤ ε}, rationalCutOpenIntervalValue p.val.1 p.val.2 C := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(b-a)/ε)
  have hm0 : 0 < (m : ℚ) := lt_trans (div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) hε) hm
  let d := (b-a)/(m:ℚ)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hm0
  have hdε : 2*d ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hm
    unfold d
    rw [← mul_div_assoc]
    exact ((div_lt_iff₀ hm0).mpr (by simpa only [mul_comm] using h)).le
  let f (n : ℕ) := a + (n:ℚ)*d
  have hf0 : f 0 = a := by simp [f]
  have hfm : f m = b := by
    dsimp only [f,d]
    field_simp
    ring
  let P (n : ℕ) := (rationalNameTag (f n) ∈ᴮ C)
  have hCross := crossing_le_succ P m
  have hlhs : P 0 ⊓ (P m)ᶜ = (rationalNameTag a ∈ᴮ C) ⊓ (rationalNameTag b ∈ᴮ C)ᶜ := by
    simp only [P,hf0,hfm]
  rw [← hlhs]
  refine hCross.trans (iSup_le fun j => ?_)
  have hCost : f (j.val+2) - f j.val ≤ ε := by
    unfold f
    push_cast
    linarith
  have hLt : f (j.val+1) < f (j.val+2) := by
    unfold f
    push_cast
    linarith
  let p : {p : ℚ × ℚ // p.2-p.1 ≤ ε} := ⟨(f j.val,f (j.val+2)),hCost⟩
  apply le_iSup_of_le p
  refine le_inf inf_le_left (le_iSup_of_le (rationalNameTag (f (j.val+1))) ?_)
  rw [checkedRational_mem,rationalNameLess_tags,if_pos hLt,top_inf_eq,top_inf_eq]
  exact inf_le_right

/-- Boolean validity of the named cut forces coverage by the family of all
checked rational intervals shorter than the chosen tolerance. -/
theorem dedekindCut_shortInterval {I : Type} (C : Name I) (ε : ℚ) (hε : 0 < ε) :
    rationalDedekindCutValue C ≤
      ⨆ p : {p : ℚ × ℚ // p.2 - p.1 ≤ ε}, rationalCutOpenIntervalValue p.val.1 p.val.2 C := by
  let Γ := rationalDedekindCutValue C
  have hN : Γ ≤ ⨆ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⊓ (q ∈ᴮ C) :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hP : Γ ≤ ⨆ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⊓ (q ∈ᴮ C)ᶜ :=
    inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hDown : Γ ≤ ⨅ p : Name I, (p ∈ᴮ rationalNameCarrier I) ⟹
      ⨅ q : Name I, (q ∈ᴮ rationalNameCarrier I) ⟹
        ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C)) :=
    inf_le_left.trans inf_le_right
  rw [rationalNameCarrier_exists _ bSet.B_ext_mem_left] at hN
  rw [rationalNameCarrier_exists _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left))] at hP
  have hΓ := le_inf (le_inf hN hP) (le_refl Γ)
  refine hΓ.trans ?_
  rw [iSup_inf_iSup,iSup_inf_eq]
  apply iSup_le
  rintro ⟨a,b⟩
  by_cases h : a < b
  · exact inf_le_left.trans (smallIntervals_of_ground_window C a b ε h hε)
  · push Not at h
    rcases h.eq_or_lt with he | hb
    · subst b
      rw [inf_compl_eq_bot,bot_inf_eq]
      exact bot_le
    · have hB := hDown.trans (iInf_le _ (rationalNameTag b))
      rw [checkedRational_mem,top_imp] at hB
      have hA := hB.trans (iInf_le _ (rationalNameTag a))
      rw [checkedRational_mem,top_imp,rationalNameLess_tags,if_pos hb,top_inf_eq] at hA
      have hForce : ((rationalNameTag a ∈ᴮ C) ⊓ (rationalNameTag b ∈ᴮ C)ᶜ) ⊓ Γ ≤
          (rationalNameTag b ∈ᴮ C) :=
        (le_inf (inf_le_right.trans hA) (inf_le_left.trans inf_le_left)).trans bv_imp_elim
      exact (le_inf hForce (inf_le_left.trans inf_le_right)).trans (inf_compl_eq_bot.le.trans bot_le)

private theorem interval_ext_left {I : Type} (b C : Name I) :
    bSet.B_ext (fun a => namedRationalCutOpenIntervalValue a b C) :=
  bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const

private theorem interval_ext_right {I : Type} (a C : Name I) :
    bSet.B_ext (fun b => namedRationalCutOpenIntervalValue a b C) :=
  bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun q => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf (rationalNameLess_congr_right q) bSet.B_ext_const)))

private theorem intervalLength_ext_left {I : Type} (ε : ℚ) (b : Name I) :
    bSet.B_ext (fun a => rationalIntervalLengthValue ε a b) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

private theorem intervalLength_ext_right {I : Type} (ε : ℚ) (a : Name I) :
    bSet.B_ext (fun b => rationalIntervalLengthValue ε a b) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)

theorem rationalIntervalLengthValue_rational {I : Type} (ε : ℚ) (a b : Name I) :
    rationalIntervalLengthValue ε a b ≤ (a ∈ᴮ rationalNameCarrier I) ⊓ (b ∈ᴮ rationalNameCarrier I) := by
  apply iSup_le
  intro p
  have hA : (⊤ : Alg I) ≤ (rationalNameTag p.val.1 ∈ᴮ rationalNameCarrier I) :=
    (checkedRational_mem p.val.1).ge
  have hB : (⊤ : Alg I) ≤ (rationalNameTag p.val.2 ∈ᴮ rationalNameCarrier I) :=
    (checkedRational_mem p.val.2).ge
  apply le_inf
  · exact bSet.bv_rw' (H := inf_le_left) (ϕ := fun x => x ∈ᴮ rationalNameCarrier I) (h_congr := bSet.B_ext_mem_left)
      (H_new := le_top.trans hA)
  · exact bSet.bv_rw' (H := inf_le_right) (ϕ := fun x => x ∈ᴮ rationalNameCarrier I) (h_congr := bSet.B_ext_mem_left)
      (H_new := le_top.trans hB)

/-- Maximum principle: on any condition where the cut is valid, choose named
endpoints giving a short open interval around it. -/
theorem exists_namedShortRationalInterval {I : Type} (Γ : Alg I) (C : Name I)
    (hC : Γ ≤ rationalDedekindCutValue C) {ε : ℚ} (hε : 0 < ε) :
    ∃ a b : Name I, Γ ≤ rationalIntervalLengthValue ε a b ⊓ namedRationalCutOpenIntervalValue a b C := by
  let P (a b : Name I) := rationalIntervalLengthValue ε a b ⊓ namedRationalCutOpenIntervalValue a b C
  have hL : bSet.B_ext (fun a => ⨆ b : Name I, P a b) :=
    bSet.B_ext_iSup (h := fun b => bSet.B_ext_inf (intervalLength_ext_left ε b) (interval_ext_left b C))
  have hR (a : Name I) : bSet.B_ext (P a) :=
    bSet.B_ext_inf (intervalLength_ext_right ε a) (interval_ext_right a C)
  have h : Γ ≤ ⨆ a : Name I, ⨆ b : Name I, P a b := by
    refine (hC.trans (dedekindCut_shortInterval C ε hε)).trans (iSup_le fun p => ?_)
    apply le_iSup_of_le (rationalNameTag p.val.1)
    apply le_iSup_of_le (rationalNameTag p.val.2)
    apply le_inf _ le_rfl
    exact le_iSup_of_le p (le_inf bSet.bv_refl bSet.bv_refl)
  obtain ⟨a,ha⟩ := bSet.exists_convert h hL
  obtain ⟨b,hb⟩ := bSet.exists_convert ha (hR a)
  exact ⟨a,b,hb⟩

#print axioms dedekindCut_shortInterval
#print axioms exists_namedShortRationalInterval

end A4RationalCovers
