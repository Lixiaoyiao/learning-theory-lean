import LeanPapers.LowRankCuts.ActivationExtraction
import LeanPapers.LowRankCuts.DNFSingleBlockConflicts

/-! The population lower bound in Theorem C.1, with its width trimming and
the single-point conflict argument applied to the extracted switches. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

open ActivationLayers

abbrev TribesCube (m w : ℕ) := Cube (Fin m × Fin w)

private def topRow (w : ℕ) : Cube (Fin w) := fun _ => true

private def rowsAccept {m w : ℕ} {T : Type*} (terms : Finset T)
    (conj : T → Conjunction (Fin m × Fin w)) (rows : Fin m → Cube (Fin w)) : Bool :=
  decide (∃ i ∈ terms, (conj i).holds ((Equiv.curry (Fin m) (Fin w) Bool).symm rows))

def tribesBestConstantError (m w : ℕ) : ℝ :=
  min (zeroMass (topRow w) m) (1-zeroMass (topRow w) m)

private theorem nativeTribesTerm_width {m w : ℕ} (i : Fin m) :
    (nativeTribesTerm m w i).support.card = w := by
  have h : (nativeTribesTerm m w i).support = ({i} : Finset (Fin m)) ×ˢ Finset.univ := by
    ext ⟨j,k⟩
    simp [nativeTribesTerm,eq_comm]
  rw [h,Finset.card_product]
  simp

/-- Active-block count has mean exactly m times the uniform mass of one
all-true block. This bound uses no asymptotic approximation. -/
theorem tribesActivation_mean (m w : ℕ) :
    average (fun x : Fin m → Cube (Fin w) => ((activeSet (topRow w) x).card:ℝ)) =
      (m:ℝ)*tribesBlockProbability w := by
  let e := Equiv.curry (Fin m) (Fin w) Bool
  rw [← average_equiv e]
  have hPoint (x : TribesCube m w) :
      ((activeSet (topRow w) (e x)).card:ℝ) = ∑ i : Fin m, indicator (nativeTribesTerm m w i).holds x := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    change (∑ i ∈ Finset.univ.filter (fun i => (e x) i = topRow w), (1:ℝ)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have h : (e x) i = topRow w ↔ (nativeTribesTerm m w i).holds x :=
      (nativeTribesTerm_holds i x).symm
    by_cases hi : (e x) i = topRow w
    · simp [hi,indicator,h.mp hi]
    · have hn : ¬(nativeTribesTerm m w i).holds x := fun hc => hi (h.mpr hc)
      simp [hi,indicator,hn]
  simp_rw [hPoint]
  have hAvg : average (fun x : TribesCube m w => ∑ i : Fin m, indicator (nativeTribesTerm m w i).holds x) =
      ∑ i : Fin m, average (indicator (nativeTribesTerm m w i).holds) := by
    unfold average
    rw [Finset.sum_comm,Finset.mul_sum]
  rw [hAvg]
  simp_rw [conjunction_mass,nativeTribesTerm_width]
  simp [tribesBlockProbability,nsmul_eq_mul]

private theorem tribes_zero_iff {m w : ℕ} (x : TribesCube m w) :
    (activeSet (topRow w) ((Equiv.curry (Fin m) (Fin w) Bool) x)).card = 0 ↔
      ¬ ∃ i, tribesRow x i = fun _ => true := by
  rw [Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
  simp only [Finset.Nonempty,mem_activeSet]
  rfl

/-- The mass of the zero layer is the probability that all m blocks
remain inactive. -/
theorem tribes_zero_activation_mass (m w : ℕ) :
    zeroMass (topRow w) m = (1-tribesBlockProbability w)^m := by
  let e := Equiv.curry (Fin m) (Fin w) Bool
  have hPoint : tribesSigned (m := m) (w := w) =
      fun x => 1-2*indicator (fun a => (activeSet (topRow w) a).card = 0) (e x) := by
    funext x
    have hz := tribes_zero_iff x
    by_cases h : ∃ i, tribesRow x i = fun _ => true
    · have hne : (activeSet (topRow w) (e x)).card ≠ 0 := fun h₀ => hz.mp h₀ h
      simp [tribesSigned,h,indicator, hne]
    · have hzero : (activeSet (topRow w) (e x)).card = 0 := hz.mpr h
      norm_num [tribesSigned,h,indicator,hzero]
  have hW (x : TribesCube m w) : walsh (fun _ => false) x = 1 := by
    simp [walsh,walshBit]
  have h := tribes_constant_coefficient m w
  unfold walshCoeff correlation at h
  simp only [hW,mul_one] at h
  rw [hPoint,average_sub,average_const,average_const_mul,average_equiv e] at h
  unfold zeroMass eventMass
  linarith

theorem tribesBestConstantError_eq (m w : ℕ) :
    tribesBestConstantError m w = min ((1-tribesBlockProbability w)^m)
      (1-(1-tribesBlockProbability w)^m) := by
  simp only [tribesBestConstantError,tribes_zero_activation_mass]

private theorem activationRisk_rowsAccept {m w : ℕ} {T : Type*} (terms : Finset T)
    (conj : T → Conjunction (Fin m × Fin w)) :
    activationRisk (topRow w) (rowsAccept terms conj) =
      signedError tribesSigned (dnfSign terms (fun i => (conj i).holds)) := by
  let e := Equiv.curry (Fin m) (Fin w) Bool
  have h1 : IsSigned (tribesSigned (m := m) (w := w)) := by
    intro x
    unfold tribesSigned
    split <;> simp
  have h2 : IsSigned (dnfSign terms (fun i => (conj i).holds)) := by
    intro x
    unfold dnfSign
    split <;> simp
  rw [signedError_eq_disagreement h1 h2]
  unfold activationRisk eventMass disagreement
  rw [← average_equiv e]
  apply congrArg average
  funext x
  have hz := tribes_zero_iff x
  change indicator _ (e x) = _
  unfold indicator tribesSigned dnfSign
  by_cases ht : ∃ i, tribesRow x i = fun _ => true
  · have hn : activeSet (topRow w) (Function.curry x) ≠ ∅ := fun hc => hz.mp (Finset.card_eq_zero.mpr hc) ht
    by_cases ha : ∃ i ∈ terms, (conj i).holds x <;> norm_num [ht,hn,rowsAccept,e,ha]
  · have hc : activeSet (topRow w) (Function.curry x) = ∅ := Finset.card_eq_zero.mp (hz.mpr ht)
    by_cases ha : ∃ i ∈ terms, (conj i).holds x <;> norm_num [ht,hc,rowsAccept,e,ha]

private theorem tribes_inactive_nonempty (w : ℕ) (hw : 0 < w) : Nonempty (InactiveRows (topRow w)) :=
  ⟨⟨fun _ => false,fun h => by
    have hb := congrFun h ⟨0,hw⟩
    contradiction⟩⟩

private theorem tribes_switch_bounds {m w S W t : ℕ} (ht : 0 < t)
    (conj : Fin S → Conjunction (Fin m × Fin w)) (keep : Finset (Fin S))
    (hWidth : ∀ i ∈ keep, (conj i).support.card ≤ W)
    (hAmb : ∀ z, ambiguityCount conj z ≤ t)
    (x : Fin m → Cube (Fin w))
    (hReject : rowsAccept keep conj x = false) (hSwitch : 0 < (switchSet (topRow w) (rowsAccept keep conj) x).card) :
    let M := (switchSet (topRow w) (rowsAccept keep conj) x).card
    M ≤ S ∧ M ≤ t*(2*W-1) := by
  let Q := switchSet (topRow w) (rowsAccept keep conj) x
  obtain ⟨i₀,hi₀⟩ := Finset.card_pos.mp hSwitch
  letI : Nonempty ↥Q := ⟨⟨i₀,hi₀⟩⟩
  let own (p : Fin m × Fin w) : Q := if hi : p.1 ∈ Q then ⟨p.1,hi⟩ else ⟨i₀,hi₀⟩
  let terms (i : ↥keep) := conj i.val
  let z := (Equiv.curry (Fin m) (Fin w) Bool).symm x
  let shift (i : Q) := (Equiv.curry (Fin m) (Fin w) Bool).symm (Function.update x i.val (topRow w))
  have hOff (i : Q) (p : Fin m × Fin w) (h : own p ≠ i) : shift i p = z p := by
    have he : p.1 ≠ i.val := by
      intro he
      apply h
      exact Subtype.ext (show (own p).val = i.val by simp [own,he])
    exact congrFun (Function.update_of_ne he (topRow w) x) _
  have hBase (i : ↥keep) : ¬(terms i).holds z := by
    intro hi
    have hh : rowsAccept keep conj x = true := by
      simp only [rowsAccept,decide_eq_true_eq]
      exact ⟨i.val,i.property,hi⟩
    exact Bool.false_ne_true (hReject.symm.trans hh)
  have hAccept (i : Q) : ∃ j : ↥keep, (terms j).holds (shift i) := by
    have hi := ((mem_switchSet (topRow w) (rowsAccept keep conj) x i.val).mp i.property).2.2
    simp only [rowsAccept,decide_eq_true_eq] at hi
    obtain ⟨j,hj,htrue⟩ := hi
    exact ⟨⟨j,hj⟩,htrue⟩
  let selected (i : Q) : ↥keep := (hAccept i).choose
  have hAmb' (u) : ambiguityCount terms u ≤ t := by
    apply le_trans _ (hAmb u)
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  obtain ⟨hS,hW⟩ := dnf_accepting_block_switch_bounds own terms selected z shift ht hOff hBase
    (fun i => (hAccept i).choose_spec) (fun i => hWidth _ (selected i).property) hAmb'
  rw [Fintype.card_coe,Fintype.card_coe] at hS
  rw [Fintype.card_coe] at hW
  exact ⟨hS.trans (Finset.card_le_univ keep |>.trans_eq (Fintype.card_fin _)),hW⟩

private theorem tribes_trim_error {m w S W : ℕ}
    (conj : Fin S → Conjunction (Fin m × Fin w)) :
    let keep := Finset.univ.filter (fun i => (conj i).support.card ≤ W)
    signedError tribesSigned (dnfSign keep (fun i => (conj i).holds)) ≤
      signedError tribesSigned (dnfSign Finset.univ (fun i => (conj i).holds)) +
        (S:ℝ)*((2:ℝ)^W)⁻¹ := by
  let keep := Finset.univ.filter (fun i => (conj i).support.card ≤ W)
  let f := tribesSigned (m := m) (w := w)
  let g := dnfSign Finset.univ (fun i => (conj i).holds)
  let h := dnfSign keep (fun i => (conj i).holds)
  change signedError f h ≤ signedError f g + _
  have hPoint (x : TribesCube m w) : f x*g x - f x*h x ≤ (g x-h x)^2/2 := by
    unfold f g h tribesSigned dnfSign
    split <;> split <;> split <;> norm_num
  have hAve := average_mono hPoint
  simp only [average_sub,div_eq_mul_inv,average_mul_const] at hAve
  change correlation f g - correlation f h ≤ l2Sq (fun x => g x-h x) * 2⁻¹ at hAve
  have hw := width_trimming (Finset.univ : Finset (Fin S)) conj W
  rw [Finset.card_univ,Fintype.card_fin] at hw
  change l2Sq (fun x => g x-h x) ≤ _ at hw
  unfold signedError
  linarith

/-- The finite lower bound in Appendix C for any width threshold with the
stated trimming budget. An advantage η yields at least η m/4 − 1
selected terms and forces t(2W−1) to be at least that large. -/
theorem tribes_ambiguity_term_width_lower {m w S W t : ℕ} {η : ℝ}
    (hm : 0 < m) (hw : 0 < w) (ht : 0 < t) (hSize : 0 < η*(m:ℝ)/4-1)
    (hMean : (m:ℝ)*tribesBlockProbability w ≤ 1)
    (conj : Fin S → Conjunction (Fin m × Fin w))
    (hAmb : ∀ z, ambiguityCount conj z ≤ t)
    (hErr : signedError tribesSigned (dnfSign Finset.univ (fun i => (conj i).holds)) ≤
      tribesBestConstantError m w-η)
    (hTrim : (S:ℝ)*((2:ℝ)^W)⁻¹ ≤ η/2) :
    η*(m:ℝ)/4-1 ≤ (S:ℝ) ∧ η*(m:ℝ)/4-1 ≤ ((t*(2*W-1):ℕ):ℝ) := by
  let keep := Finset.univ.filter (fun i => (conj i).support.card ≤ W)
  have he := tribes_trim_error (W := W) conj
  change signedError tribesSigned (dnfSign keep (fun i => (conj i).holds)) ≤ _ at he
  rw [← activationRisk_rowsAccept keep] at he
  have hGap : η/2 ≤ min (zeroMass (topRow w) m) (1-zeroMass (topRow w) m) -
      activationRisk (topRow w) (rowsAccept keep conj) := by
    unfold tribesBestConstantError at hErr
    linarith
  obtain ⟨x,hReject,hCount⟩ := exists_many_accepting_switches (topRow w) (rowsAccept keep conj)
    (tribes_inactive_nonempty w hw) hm ((tribesActivation_mean m w).trans_le hMean)
    (show 0 < η/2*(m:ℝ)/2-1 by linarith) hGap
  have hStrict : 0 < (switchSet (topRow w) (rowsAccept keep conj) x).card := by
    exact_mod_cast (show 0 < ((switchSet (topRow w) (rowsAccept keep conj) x).card:ℝ) by linarith)
  obtain ⟨hS,hW⟩ := tribes_switch_bounds ht conj keep (fun _ hi => (Finset.mem_filter.mp hi).2)
    hAmb x hReject hStrict
  have hSr : ((switchSet (topRow w) (rowsAccept keep conj) x).card:ℝ) ≤ (S:ℝ) := by exact_mod_cast hS
  have hWr : ((switchSet (topRow w) (rowsAccept keep conj) x).card:ℝ) ≤
      ((t*(2*W-1):ℕ):ℝ) := by exact_mod_cast hW
  exact ⟨by linarith,by linarith⟩

end
end LeanPapers.LowRankCuts
