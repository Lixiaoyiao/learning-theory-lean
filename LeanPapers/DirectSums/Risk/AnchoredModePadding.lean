import LeanPapers.DirectSums.Risk.ConstantCurve

/-! Padding inactive observations with arbitrarily small fresh label masses. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def anchoredNatConcepts : Set (Bool → ℕ) := Set.range (fun (y : ℕ) (x : Bool) => if x then y else 0)

def activeLabelMode {n : ℕ} (s : LabeledSample Bool ℕ n) : ℕ :=
  let T := Finset.univ.filter (fun i => (s i).1)
  if hT : T.Nonempty then (s (firstModePosition T (fun i => (s i).2) hT)).2 else 0

def anchoredModeLearner (n : ℕ) : Learner Bool ℕ n := fun s x => if x then activeLabelMode s else 0

private theorem modePosition_congr_on {I Y : Type*} [LinearOrder I] (S : Finset I) (s t : I → Y)
    (hS : S.Nonempty) (h : ∀ i ∈ S, s i = t i) : firstModePosition S s hS = firstModePosition S t hS := by
  have hcount (i : I) (hi : i ∈ S) : sampleLabelCount S s (s i) = sampleLabelCount S t (t i) := by
    unfold sampleLabelCount
    congr 1
    ext j
    simp only [Finset.mem_filter]
    by_cases hj : j ∈ S
    · simp [h j hj,h i hi]
    · simp [hj]
  have he : modalPositions S s = modalPositions S t := by
    ext i
    simp only [modalPositions,Finset.mem_filter]
    constructor
    · rintro ⟨hi,hi'⟩
      exact ⟨hi,fun j hj => (hcount j hj).symm.le.trans ((hi' j hj).trans_eq (hcount i hi))⟩
    · rintro ⟨hi,hi'⟩
      exact ⟨hi,fun j hj => (hcount j hj).le.trans ((hi' j hj).trans_eq (hcount i hi).symm)⟩
  apply le_antisymm
  · apply Finset.min'_le
    rw [he]
    exact firstModePosition_mem_modal _ _ _
  · apply Finset.min'_le
    rw [← he]
    exact firstModePosition_mem_modal _ _ _

private theorem Law.expect_prod_pair {A B : Type*} [Fintype A] [Fintype B] (q : Law A) (p : Law B) (f : A×B → ℝ) :
    (q.prod p).expect f = q.expect (fun a => p.expect (fun b => f (a,b))) := by
  unfold Law.expect Law.prod
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

private theorem Law.map_prod_fst' {A B : Type*} [Fintype A] [Fintype B] (q : Law A) (p : Law B) :
    (q.prod p).map Prod.fst = q := by
  ext a
  have h : ((q.prod p).map Prod.fst).mass a = (q.prod p).eventMass (fun z => z.1 = a) :=
    (Law.eventMass_eq_sum _ _).symm
  rw [h,Law.eventMass,Law.expect_prod_pair]
  simp [Law.expect,mul_ite,p.sum_mass]

private theorem Law.map_prod_snd' {A B : Type*} [Fintype A] [Fintype B] (q : Law A) (p : Law B) :
    (q.prod p).map Prod.snd = p := by
  ext b
  have h : ((q.prod p).map Prod.snd).mass b = (q.prod p).eventMass (fun z => z.2 = b) :=
    (Law.eventMass_eq_sum _ _).symm
  rw [h,Law.eventMass,Law.expect_prod_pair]
  change (q.expect (fun _ => p.expect (fun a => @ite ℝ (a = b) (Classical.propDecidable _) 1 0))) = p.mass b
  rw [Law.expect_const]
  simp [Law.expect,mul_ite]

private def uniformPaddingLaw (K : ℕ) : Law (Fin (K+1)) where
  mass _ := ((K : ℝ)+1)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have h : ((K : ℝ)+1) ≠ 0 := by positivity
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_inv_cancel₀ h]

private def activeMass (p : FiniteAtomLaw (Bool × ℕ)) (y : ℕ) : ℝ :=
  p.law.eventMass (fun z => z.val = (true,y))

private theorem activeMass_nonneg (p : FiniteAtomLaw (Bool × ℕ)) (y : ℕ) : 0 ≤ activeMass p y :=
  p.law.expect_nonneg _ (fun _ => by split <;> norm_num)

private def anchorMass (p : FiniteAtomLaw (Bool × ℕ)) : ℝ := p.law.eventMass (fun z => z.val = (false,0))

private theorem anchored_risk_at_label (p : FiniteAtomLaw (Bool × ℕ)) (y : ℕ) :
    p.populationLoss (fun x => if x then y else 0) = 1 - (anchorMass p + activeMass p y) := by
  let A (z : ↥p.atoms) := @ite ℝ (z.val = (false,0)) (Classical.propDecidable _) 1 0
  let W (z : ↥p.atoms) := @ite ℝ (z.val = (true,y)) (Classical.propDecidable _) 1 0
  have he (z : ↥p.atoms) : error (if z.val.1 then y else 0) z.val.2 =
      1 - (A z + W z) := by
    rcases z with ⟨⟨x,b⟩,hb⟩
    cases x with
    | false =>
      by_cases h : b = 0
      · subst b; simp [A,W,error]
      · simp [A,W,error,h,Ne.symm h]
    | true =>
      by_cases h : b = y
      · subst b; simp [A,W,error]
      · simp [A,W,error,h,Ne.symm h]
  change p.law.expect (fun z => error (if z.val.1 then y else 0) z.val.2) = 1-(p.law.expect A+p.law.expect W)
  rw [funext he,Law.expect_sub,Law.expect_const,Law.expect_add]

private theorem anchored_expectedLoss_eq (p : FiniteAtomLaw (Bool × ℕ)) (n : ℕ) :
    p.expectedLoss (anchoredModeLearner (n+1)) =
      1 - (anchorMass p + (Law.pi (fun _ : Fin (n+1) => p.law)).expect
        (fun s => activeMass p (activeLabelMode (fun i => (s i).val)))) := by
  unfold FiniteAtomLaw.expectedLoss anchoredModeLearner
  simp only [anchored_risk_at_label,Law.expect_sub,Law.expect_const,Law.expect_add]

/-- For any finite labeled law, the active-label mode has excess no larger than
the constant curve. Fresh collisions do not affect the comparison: a winning
fresh label has small true mass, even when its observed count is large. -/
theorem finiteAtom_anchoredMode_le_curve (p : FiniteAtomLaw (Bool × ℕ)) (n y : ℕ) :
    p.expectedLoss (anchoredModeLearner (n+1)) ≤
      p.populationLoss (fun x => if x then y else 0) + finiteConstantCurve n := by
  let succ := (Law.pi (fun _ : Fin (n+1) => p.law)).expect (fun s => activeMass p (activeLabelMode (fun i => (s i).val)))
  rw [anchored_expectedLoss_eq,anchored_risk_at_label]
  suffices h : activeMass p y - succ ≤ finiteConstantCurve n by
    change 1-(anchorMass p+succ) ≤ 1-(anchorMass p+activeMass p y)+finiteConstantCurve n
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  have hK' : ((K : ℝ)+1)⁻¹ ≤ ε := by
    apply (inv_le_comm₀ (show 0 < (K : ℝ)+1 by positivity) hε).mpr
    rw [← one_div]
    linarith
  let S := insert 0 (p.atoms.image Prod.snd)
  let label (a : ↥p.atoms) : ↥S := ⟨a.val.2,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ a.property)⟩
  let q := p.law.prod (uniformPaddingLaw K)
  let pad (z : ↥p.atoms × Fin (K+1)) : ↥S ⊕ Fin (K+1) :=
    if z.1.val.1 then Sum.inl (label z.1) else Sum.inr z.2
  let P := q.map pad
  letI : Nonempty (↥S ⊕ Fin (K+1)) := ⟨Sum.inr 0⟩
  have hmassInl (a : ↥S) : P.mass (Sum.inl a) = activeMass p a.val := by
    have h : P.mass (Sum.inl a) = q.eventMass (fun z => pad z = Sum.inl a) := (Law.eventMass_eq_sum _ _).symm
    rw [h]
    have hpoint (z : ↥p.atoms × Fin (K+1)) : pad z = Sum.inl a ↔ z.1.val = (true,a.val) := by
      cases hb : z.1.val.1 <;> simp [pad,hb,label,Prod.ext_iff,Subtype.ext_iff]
    unfold activeMass Law.eventMass
    simp_rw [hpoint]
    unfold q
    rw [Law.expect_prod_pair]
    apply congrArg p.law.expect
    funext z
    by_cases hz : z.val = (true,a.val) <;> simp [hz]
  have hmassInr (a : Fin (K+1)) : P.mass (Sum.inr a) ≤ ((K : ℝ)+1)⁻¹ := by
    have h : P.mass (Sum.inr a) = q.eventMass (fun z => pad z = Sum.inr a) := (Law.eventMass_eq_sum _ _).symm
    rw [h]
    have himp (z : ↥p.atoms × Fin (K+1)) (hz : pad z = Sum.inr a) : z.2 = a := by
      by_cases hx : z.1.val.1 = true <;> simp [pad,hx] at hz
      exact hz
    refine (q.eventMass_mono himp).trans_eq ?_
    rw [Law.eventMass_eq_sum]
    change (q.map Prod.snd).mass a = _
    rw [show q.map Prod.snd = uniformPaddingLaw K from Law.map_prod_snd' _ _]
    rfl
  have hbest : activeMass p y ≤ finiteLabelBestMass P := by
    by_cases hy : y ∈ S
    · exact (hmassInl ⟨y,hy⟩).ge.trans (labelMass_le_finiteLabelBestMass P (Sum.inl ⟨y,hy⟩))
    · have he (a : ↥p.atoms) : a.val ≠ (true,y) := by
        intro he
        have ha : a.val.2 = y := congrArg Prod.snd he
        exact hy (ha ▸ (label a).property)
      unfold activeMass Law.eventMass
      simp only [he, if_false, Law.expect_const]
      exact (P.mass_nonneg (Sum.inr 0)).trans (labelMass_le_finiteLabelBestMass P (Sum.inr 0))
  have hpoint (s : Fin (n+1) → ↥p.atoms × Fin (K+1)) :
      P.mass (empiricalLabelMode (pad ∘ s)) ≤
        activeMass p (activeLabelMode (fun i => (s i).1.val)) + ((K : ℝ)+1)⁻¹ := by
    let i := firstModePosition Finset.univ (pad ∘ s) Finset.univ_nonempty
    let T : Finset (Fin (n+1)) := Finset.univ.filter (fun j => (s j).1.val.1)
    change P.mass (pad (s i)) ≤ _
    by_cases hsi : (s i).1.val.1 = true
    · have hi : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsi⟩
      have hT : T.Nonempty := ⟨i,hi⟩
      let base (j : Fin (n+1)) := label (s j).1
      have hpad (j : Fin (n+1)) (hj : j ∈ T) : (pad ∘ s) j = Sum.inl (base j) := by
        have hb := (Finset.mem_filter.mp hj).2
        simp [pad,base,hb]
      have hcounts (j : Fin (n+1)) (hj : j ∈ T) :
          sampleLabelCount T (pad ∘ s) ((pad ∘ s) j) = sampleLabelCount Finset.univ (pad ∘ s) ((pad ∘ s) j) := by
        unfold sampleLabelCount
        congr 1
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨fun h => h.2,fun he => ⟨?_,he⟩⟩
        by_cases hk : (s k).1.val.1 = true
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
        · rw [hpad j hj] at he
          simp [pad,hk] at he
      have hfirst : firstModePosition T (pad ∘ s) hT = i :=
        firstModePosition_eq_subset Finset.univ T _ Finset.univ_nonempty hT (Finset.subset_univ _) hi hcounts
      have hb₁ := modePosition_congr_on T (pad ∘ s) (Sum.inl ∘ base) hT hpad
      have hb₂ := firstModePosition_comp_injective T base hT (Sum.inl : ↥S → ↥S ⊕ Fin (K+1)) Sum.inl_injective
      have hb₃ := firstModePosition_comp_injective T base hT (Subtype.val : ↥S → ℕ) Subtype.val_injective
      have hactive : activeLabelMode (fun j => (s j).1.val) = (s i).1.val.2 := by
        have he : firstModePosition T (fun j => (s j).1.val.2) hT = i :=
          hb₃.trans (hb₂.symm.trans (hb₁.symm.trans hfirst))
        unfold activeLabelMode
        change (if h : T.Nonempty then (s (firstModePosition T (fun j => (s j).1.val.2) h)).1.val.2 else 0) = _
        rw [dif_pos hT,he]
      rw [hactive,show pad (s i) = Sum.inl (label (s i).1) by simp [pad,hsi],hmassInl]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show pad (s i) = Sum.inr (s i).2 by simp [pad,hsi]]
      exact (hmassInr _).trans (le_add_of_nonneg_left (activeMass_nonneg _ _))
  have hmexpect : (Law.pi (fun _ : Fin (n+1) => P)).expect (fun s => P.mass (empiricalLabelMode s)) ≤
      succ + ((K : ℝ)+1)⁻¹ := by
    have h := (Law.pi (fun _ : Fin (n+1) => q)).expect_mono hpoint
    rw [Law.expect_add,Law.expect_const] at h
    have ha : (Law.pi (fun _ : Fin (n+1) => q)).map (fun s i => pad (s i)) = Law.pi (fun _ : Fin (n+1) => P) :=
      Law.map_pi _ _
    have hb : (Law.pi (fun _ : Fin (n+1) => q)).map (fun s i => (s i).1) = Law.pi (fun _ : Fin (n+1) => p.law) := by
      rw [Law.map_pi]
      simp only [q,Law.map_prod_fst']
    rw [← ha,Law.expect_map]
    change _ ≤ (Law.pi (fun _ : Fin (n+1) => p.law)).expect (fun s => activeMass p (activeLabelMode (fun i => (s i).val))) + _
    rw [← hb,Law.expect_map]
    exact h
  have hReg := finiteModalRegret_le_curve P n
  unfold finiteModalRegret at hReg
  linarith only [hReg,hmexpect,hbest,hK']

end LeanPapers.DirectSums.Risk
