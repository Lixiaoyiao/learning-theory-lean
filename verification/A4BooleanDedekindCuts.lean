import A4CheckedRationals
import A4GeneratedBorel

/-! Actual Dedekind cuts and sums in an arbitrary Boolean-valued model. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev rationalTag (q : ℚ) : bSet B := modelRationalNameTag q

def cutName (w : ℚ → B) : bSet B := bSet.set_of_indicator (u := modelRationalNameCarrier B) w

theorem cutName_subset (w : ℚ → B) : (⊤ : B) ≤ cutName w ⊆ᴮ modelRationalNameCarrier B :=
  bSet.check_set_of_indicator_subset

theorem cutName_mem (w : ℚ → B) (q : ℚ) : (rationalTag q ∈ᴮ cutName w) = w q := by
  rw [bSet.mem_unfold]
  change (⨆ r : ℚ, w r ⊓ (rationalTag q =ᴮ rationalTag r)) = w q
  apply le_antisymm (iSup_le fun r => ?_) (le_iSup_of_le q (le_inf le_rfl bSet.bv_refl))
  by_cases h : q = r
  · simpa only [h] using (inf_le_left : w r ⊓ (rationalTag q =ᴮ rationalTag r) ≤ w r)
  · rw [modelRationalNameTag_neq h,inf_bot_eq]
    exact bot_le

theorem cutSubset_of_checked {Γ : B} {C D : bSet B} (hC : Γ ≤ C ⊆ᴮ modelRationalNameCarrier B)
    (h : ∀ q : ℚ, Γ ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag q ∈ᴮ D) :
    Γ ≤ C ⊆ᴮ D := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro p
  rw [← deduction]
  let Δ := Γ ⊓ (p ∈ᴮ C)
  have hp : Δ ≤ p ∈ᴮ modelRationalNameCarrier B :=
    bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right
  have hQ : (p ∈ᴮ modelRationalNameCarrier B) = ⨆ q : ℚ, (p =ᴮ rationalTag q) := by
    rw [bSet.mem_unfold]
    exact iSup_congr (fun _ => top_inf_eq _)
  have hD : Δ ⊓ (p ∈ᴮ modelRationalNameCarrier B) ≤ p ∈ᴮ D := by
    rw [hQ,inf_iSup_eq']
    apply iSup_le
    intro q
    have hAt : Δ ⊓ (p =ᴮ rationalTag q) ≤ rationalTag q ∈ᴮ C :=
      bSet.mem_congr inf_le_right bSet.bv_refl (inf_le_left.trans inf_le_right)
    have hIn := (le_inf (inf_le_left.trans inf_le_left) hAt).trans (h q)
    exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl hIn
  exact (le_inf le_rfl hp).trans hD

def roundedCutValue (C : bSet B) : B :=
  (C ⊆ᴮ modelRationalNameCarrier B) ⊓
  (⨆ a : ℚ, rationalTag a ∈ᴮ C) ⊓
  (⨆ a : ℚ, (rationalTag a ∈ᴮ C)ᶜ) ⊓
  (⨅ ab : {ab : ℚ × ℚ // ab.1 < ab.2}, (rationalTag ab.val.2 ∈ᴮ C) ⟹ (rationalTag ab.val.1 ∈ᴮ C)) ⊓
  (⨅ a : ℚ, (rationalTag a ∈ᴮ C) ⟹ (⨆ b : {b : ℚ // a < b}, rationalTag b.val ∈ᴮ C))

private theorem roundedCut_ext : bSet.B_ext (roundedCutValue : bSet B → B) :=
  bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_subset_left
    (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_mem_right)))
    (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_neg (h := bSet.B_ext_mem_right))))
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_mem_right))))
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right)
      (h₂ := bSet.B_ext_iSup (h := fun _ => bSet.B_ext_mem_right))))

def roundedCutCarrier (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  let P := bSet.bv_powerset (modelRationalNameCarrier B)
  bSet.subset.mk (u := P) (fun i => roundedCutValue (P.func i))

theorem roundedCutCarrier_mem (C : bSet B) : (C ∈ᴮ roundedCutCarrier B) = roundedCutValue C := by
  unfold roundedCutCarrier
  rw [A4Borel.comprehension_mem_value _ _ roundedCut_ext]
  exact inf_eq_right.mpr (bSet.bv_powerset_spec.mp (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))

def checkedCut (a : ℚ) : bSet B := cutName (fun q => if q < a then ⊤ else ⊥)

theorem checkedCut_mem (a q : ℚ) : (rationalTag q ∈ᴮ (checkedCut a : bSet B)) = if q < a then ⊤ else ⊥ :=
  cutName_mem _ _

theorem checkedCut_typed (a : ℚ) : (⊤ : B) ≤ checkedCut a ∈ᴮ roundedCutCarrier B := by
  rw [roundedCutCarrier_mem]
  unfold roundedCutValue
  simp only [checkedCut_mem]
  refine le_inf (le_inf (le_inf (le_inf (cutName_subset _) ?_) ?_) ?_) ?_
  · exact le_iSup_of_le (a-1) (by rw [if_pos (by linarith)])
  · exact le_iSup_of_le a (by rw [if_neg (lt_irrefl a),compl_bot])
  · apply le_iInf
    intro p
    by_cases hp : p.val.2 < a
    · rw [if_pos hp,if_pos (p.property.trans hp),top_imp]
    · simp [hp,_root_.imp]
  · apply le_iInf
    intro q
    by_cases hq : q < a
    · rw [if_pos hq,top_imp]
      obtain ⟨r,hqr,hra⟩ := exists_between hq
      exact le_iSup_of_le (⟨r,hqr⟩ : {b : ℚ // q < b}) (by rw [if_pos hra])
    · simp [hq,_root_.imp]

theorem cut_down {Γ : B} {C : bSet B} (h : Γ ≤ C ∈ᴮ roundedCutCarrier B) {p q : ℚ} (hpq : p < q) :
    Γ ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag p ∈ᴮ C := by
  rw [roundedCutCarrier_mem] at h
  have hDown : Γ ≤ ⨅ ab : {ab : ℚ × ℚ // ab.1 < ab.2},
      (rationalTag ab.val.2 ∈ᴮ C) ⟹ (rationalTag ab.val.1 ∈ᴮ C) :=
    h.trans (inf_le_left.trans inf_le_right)
  exact deduction.mpr (hDown.trans (iInf_le _ (⟨(p,q),hpq⟩ : {ab : ℚ × ℚ // ab.1 < ab.2})))

private theorem cut_nonempty {Γ : B} {C : bSet B} (h : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ ⨆ q : ℚ, rationalTag q ∈ᴮ C :=
  (h.trans_eq (roundedCutCarrier_mem C)).trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))

private theorem cut_proper {Γ : B} {C : bSet B} (h : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ ⨆ q : ℚ, (rationalTag q ∈ᴮ C)ᶜ :=
  (h.trans_eq (roundedCutCarrier_mem C)).trans (inf_le_left.trans (inf_le_left.trans inf_le_right))

/-- Addition is defined by rational lower witnesses, with no requirement
that either internal real be a checked ground-model real. -/
def addCut (C D : bSet B) : bSet B := cutName (fun q =>
  ⨆ ab : {ab : ℚ × ℚ // q < ab.1 + ab.2}, (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D))

theorem addCut_mem (C D : bSet B) (q : ℚ) :
    (rationalTag q ∈ᴮ addCut C D) =
      ⨆ ab : {ab : ℚ × ℚ // q < ab.1 + ab.2}, (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D) :=
  cutName_mem _ _

set_option maxHeartbeats 850000 in
theorem addCut_typed {Γ : B} {C D : bSet B}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (hD : Γ ≤ D ∈ᴮ roundedCutCarrier B) :
    Γ ≤ addCut C D ∈ᴮ roundedCutCarrier B := by
  rw [roundedCutCarrier_mem]
  refine le_inf (le_inf (le_inf (le_inf (le_top.trans (cutName_subset _)) ?_) ?_) ?_) ?_
  · refine (le_inf (cut_nonempty hC) (cut_nonempty hD)).trans ?_
    rw [iSup_inf_eq']
    apply iSup_le
    intro a
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    apply le_iSup_of_le (a+b-1)
    rw [addCut_mem]
    exact le_iSup_of_le (⟨(a,b),by dsimp; linarith⟩ : {ab : ℚ × ℚ // a + b - 1 < ab.1 + ab.2}) le_rfl
  · refine (le_inf le_rfl (le_inf (cut_proper hC) (cut_proper hD))).trans ?_
    rw [iSup_inf_eq']
    simp only [inf_iSup_eq']
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    let Δ := Γ ⊓ ((rationalTag a ∈ᴮ C)ᶜ ⊓ (rationalTag b ∈ᴮ D)ᶜ)
    apply le_iSup_of_le (a+b)
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    have ha : a < ab.val.1 ∨ b < ab.val.2 := by
      by_contra! h
      exact (not_lt_of_ge (add_le_add h.1 h.2)) ab.property
    rcases ha with ha | hb
    · have hc : Δ ⊓ ((rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D)) ≤ rationalTag a ∈ᴮ C :=
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans (cut_down hC ha)
      exact (le_inf hc (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans inf_compl_eq_bot.le
    · have hd : Δ ⊓ ((rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D)) ≤ rationalTag b ∈ᴮ D :=
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans (cut_down hD hb)
      exact (le_inf hd (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  · apply le_iInf
    intro pq
    rw [← deduction,addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    rw [addCut_mem]
    exact le_iSup_of_le (⟨ab.val,pq.property.trans ab.property⟩ :
      {ab : ℚ × ℚ // pq.val.1 < ab.1 + ab.2}) inf_le_right
  · apply le_iInf
    intro q
    rw [← deduction,addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    obtain ⟨r,hqr,hr⟩ := exists_between ab.property
    apply le_iSup_of_le (⟨r,hqr⟩ : {r : ℚ // q < r})
    rw [addCut_mem]
    exact le_iSup_of_le (⟨ab.val,hr⟩ : {ab : ℚ × ℚ // r < ab.1 + ab.2}) inf_le_right

theorem addCut_checked (a b : ℚ) :
    (⊤ : B) ≤ addCut (checkedCut a) (checkedCut b) =ᴮ checkedCut (a+b) := by
  have eq (q : ℚ) : (rationalTag q ∈ᴮ addCut (checkedCut a) (checkedCut b)) =
      (rationalTag q ∈ᴮ (checkedCut (a+b) : bSet B)) := by
    rw [addCut_mem,checkedCut_mem]
    simp only [checkedCut_mem]
    by_cases h : q < a+b
    · rw [if_pos h]
      apply le_antisymm le_top
      let ε := (a+b-q)/3
      have he : 0 < ε := by dsimp [ε]; linarith
      have hq : q < (a-ε)+(b-ε) := by dsimp [ε]; linarith
      exact le_iSup_of_le (⟨(a-ε,b-ε),hq⟩ : {ab : ℚ × ℚ // q < ab.1 + ab.2})
        (by rw [if_pos (by dsimp; linarith),if_pos (by dsimp; linarith),top_inf_eq])
    · rw [if_neg h]
      apply le_antisymm _ bot_le
      apply iSup_le
      intro ab
      by_cases hA : ab.val.1 < a
      · have hB : ¬ ab.val.2 < b := fun hB => h (ab.property.trans (add_lt_add hA hB))
        rw [if_neg hB,inf_bot_eq]
      · rw [if_neg hA,bot_inf_eq]
  exact bSet.subset_ext (cutSubset_of_checked (cutName_subset _) (fun q => by rw [eq,top_inf_eq]))
    (cutSubset_of_checked (cutName_subset _) (fun q => by rw [eq,top_inf_eq]))

def scaleCut (a : ℚ) (C : bSet B) : bSet B :=
  if 0 < a then cutName (fun q => rationalTag (q/a) ∈ᴮ C) else checkedCut 0

theorem scaleCut_mem {a : ℚ} (ha : 0 < a) (C : bSet B) (q : ℚ) :
    (rationalTag q ∈ᴮ scaleCut a C) = (rationalTag (q/a) ∈ᴮ C) := by
  rw [scaleCut,if_pos ha,cutName_mem]

set_option maxHeartbeats 650000 in
theorem scaleCut_typed {Γ : B} {C : bSet B} (a : ℚ) (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ scaleCut a C ∈ᴮ roundedCutCarrier B := by
  by_cases ha : 0 < a
  · have hInv (p : ℚ) : p*a/a = p := mul_div_cancel_right₀ p ha.ne'
    rw [roundedCutCarrier_mem]
    refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
    · rw [scaleCut,if_pos ha]
      exact le_top.trans (cutName_subset _)
    · refine (cut_nonempty hC).trans (iSup_le fun p => le_iSup_of_le (p*a) ?_)
      rw [scaleCut_mem ha,hInv]
    · refine (cut_proper hC).trans (iSup_le fun p => le_iSup_of_le (p*a) ?_)
      rw [scaleCut_mem ha,hInv]
    · apply le_iInf
      intro pq
      rw [← deduction,scaleCut_mem ha,scaleCut_mem ha]
      exact cut_down hC ((div_lt_div_iff_of_pos_right ha).mpr pq.property)
    · apply le_iInf
      intro q
      have hc : Γ ≤ roundedCutValue C := hC.trans_eq (roundedCutCarrier_mem C)
      have hR : Γ ≤ (rationalTag (q/a) ∈ᴮ C) ⟹
          ⨆ b : {b : ℚ // q/a < b}, rationalTag b.val ∈ᴮ C :=
        hc.trans (inf_le_right.trans (iInf_le _ (q/a)))
      rw [← deduction,scaleCut_mem ha]
      refine (deduction.mpr hR).trans (iSup_le fun b => ?_)
      apply le_iSup_of_le (⟨b.val*a,(div_lt_iff₀ ha).mp b.property⟩ : {b : ℚ // q < b})
      rw [scaleCut_mem ha,hInv]
  · rw [scaleCut,if_neg ha]
    exact le_top.trans (checkedCut_typed 0)

theorem scaleCut_checked (a b : ℚ) (ha : 0 ≤ a) :
    (⊤ : B) ≤ scaleCut a (checkedCut b) =ᴮ checkedCut (a*b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp only [scaleCut,lt_irrefl,if_false,zero_mul]
    exact bSet.bv_refl
  · have hPos : 0 < a := h
    have eq (q : ℚ) : (rationalTag q ∈ᴮ scaleCut a (checkedCut b)) = (rationalTag q ∈ᴮ (checkedCut (a*b) : bSet B)) := by
      rw [scaleCut_mem hPos,checkedCut_mem,checkedCut_mem]
      have he : q/a < b ↔ q < a*b := (div_lt_iff₀ hPos).trans (by rw [mul_comm b a])
      by_cases hq : q < a*b
      · rw [if_pos (he.mpr hq),if_pos hq]
      · rw [if_neg (mt he.mp hq),if_neg hq]
    have hs : (⊤ : B) ≤ scaleCut a (checkedCut b) ⊆ᴮ modelRationalNameCarrier B := by
      rw [scaleCut,if_pos hPos]
      exact cutName_subset _
    exact bSet.subset_ext (cutSubset_of_checked hs (fun q => by rw [eq,top_inf_eq]))
      (cutSubset_of_checked (cutName_subset _) (fun q => by rw [eq,top_inf_eq]))

theorem addCut_congr {Γ : B} {C D E F : bSet B} (hC : Γ ≤ C =ᴮ E) (hD : Γ ≤ D =ᴮ F) :
    Γ ≤ addCut C D =ᴮ addCut E F := by
  have hl {C D E F : bSet B} (hC : Γ ≤ C =ᴮ E) (hD : Γ ≤ D =ᴮ F) : Γ ≤ addCut C D ⊆ᴮ addCut E F := by
    apply cutSubset_of_checked (C := addCut C D) (D := addCut E F) (le_top.trans (cutName_subset _))
    intro q
    rw [addCut_mem,addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    apply le_iSup_of_le ab
    exact le_inf
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hC) (inf_le_right.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hD) (inf_le_right.trans inf_le_right))
  exact bSet.subset_ext (hl hC hD) (hl (bSet.bv_symm hC) (bSet.bv_symm hD))

theorem scaleCut_congr {Γ : B} {C D : bSet B} (a : ℚ) (h : Γ ≤ C =ᴮ D) :
    Γ ≤ scaleCut a C =ᴮ scaleCut a D := by
  by_cases ha : 0 < a
  · have hs (E : bSet B) : Γ ≤ scaleCut a E ⊆ᴮ modelRationalNameCarrier B := by
      rw [scaleCut,if_pos ha]
      exact le_top.trans (cutName_subset _)
    apply bSet.subset_ext (cutSubset_of_checked (hs C) (fun q => ?_))
      (cutSubset_of_checked (hs D) (fun q => ?_))
    · rw [scaleCut_mem ha,scaleCut_mem ha]
      exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right
    · rw [scaleCut_mem ha,scaleCut_mem ha]
      exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right
  · simp only [scaleCut,if_neg ha]
    exact bSet.bv_refl

theorem weightedAdd_checked (m j : ℕ) (u p : ℚ) :
    (⊤ : B) ≤ addCut (checkedCut u) (scaleCut ((j : ℚ)/m) (checkedCut p)) =ᴮ
      checkedCut (u + ((j : ℚ)/m)*p) :=
  bSet.bv_trans (addCut_congr bSet.bv_refl (scaleCut_checked _ _ (by positivity))) (addCut_checked _ _)

#print axioms checkedCut_typed
#print axioms addCut_typed
#print axioms addCut_checked
#print axioms scaleCut_typed
#print axioms weightedAdd_checked

end A4BooleanReal
