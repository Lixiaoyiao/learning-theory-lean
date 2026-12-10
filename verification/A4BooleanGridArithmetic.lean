import A4BooleanDedekindCuts

/-! The grid's arithmetic graph ports on actual Dedekind-cut names. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem checkedCut_subset_checked (a b : ℚ) :
    ((checkedCut a : bSet B) ⊆ᴮ checkedCut b) = if a ≤ b then ⊤ else ⊥ := by
  by_cases h : a ≤ b
  · rw [if_pos h]
    apply top_unique
    apply cutSubset_of_checked (C := checkedCut a) (cutName_subset _)
    intro q
    rw [top_inf_eq,checkedCut_mem,checkedCut_mem]
    by_cases hq : q < a
    · rw [if_pos hq,if_pos (hq.trans_le h)]
    · rw [if_neg hq]; exact bot_le
  · rw [if_neg h]
    apply bot_unique
    have hA : (⊤ : B) ≤ rationalTag b ∈ᴮ checkedCut a := by
      rw [checkedCut_mem,if_pos (lt_of_not_ge h)]
    have hB : (rationalTag b ∈ᴮ (checkedCut b : bSet B)) = ⊥ := by rw [checkedCut_mem,if_neg (lt_irrefl b)]
    exact (bSet.mem_of_mem_subset (le_rfl : ((checkedCut a : bSet B) ⊆ᴮ checkedCut b) ≤ _)
      (le_top.trans hA)).trans_eq hB

private def cutLookup {K : Type} (key : K → bSet B → bSet B) (weight : K → bSet B → B) : bSet B :=
  let R := roundedCutCarrier B
  bSet.mk (K × R.type) (fun a => key a.1 (R.func a.2))
    (fun a => R.bval a.2 ⊓ weight a.1 (R.func a.2))

set_option maxHeartbeats 800000 in
private theorem cutLookup_mem {K : Type} (key : K → bSet B → bSet B) (weight : K → bSet B → B)
    (hfun : ∀ k, bSet.B_ext (weight k))
    (hkey : ∀ k C D, (key k C =ᴮ key k D) ≤ C =ᴮ D)
    (hsep : ∀ k l C D, k ≠ l → (key k C =ᴮ key l D) ≤ ⊥)
    (harg : ∀ k C D {Γ : B}, Γ ≤ C =ᴮ D → Γ ≤ key k C =ᴮ key k D)
    (k : K) (C : bSet B) :
    (key k C ∈ᴮ cutLookup key weight) = (C ∈ᴮ roundedCutCarrier B) ⊓ weight k C := by
  let R := roundedCutCarrier B
  rw [cutLookup,bSet.mem_unfold]
  change (⨆ a : K × R.type, (R.bval a.2 ⊓ weight a.1 (R.func a.2)) ⊓ (key k C =ᴮ key a.1 (R.func a.2))) = _
  apply le_antisymm
  · apply iSup_le
    rintro ⟨l,i⟩
    by_cases h : k = l
    · subst l
      have he : ((R.bval i ⊓ weight k (R.func i)) ⊓ (key k C =ᴮ key k (R.func i))) ≤ C =ᴮ R.func i :=
        inf_le_right.trans (hkey k C (R.func i))
      exact le_inf (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
        (bSet.mem_mk'' (x := R) (a := i) (inf_le_left.trans inf_le_left)))
        ((le_inf (bSet.bv_symm he) (inf_le_left.trans inf_le_right)).trans (hfun k (R.func i) C))
    · exact (inf_le_right.trans (hsep k l C (R.func i) h)).trans bot_le
  · rw [bSet.mem_unfold,iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le (k,i)
    have he : (R.bval i ⊓ (C =ᴮ R.func i)) ⊓ weight k C ≤ C =ᴮ R.func i :=
      inf_le_left.trans inf_le_right
    exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf he inf_le_right).trans (hfun k C (R.func i)))) (harg k C (R.func i) he)

private def floorKey (k : ℕ × ℕ) (C : bSet B) : bSet B :=
  bSet.pair (bSet.pair (bSet.of_nat k.1) C) (bSet.of_nat k.2)

private def floorWeight (k : ℕ × ℕ) (C : bSet B) : B :=
  if k.1 = 0 then if k.2 = 0 then ⊤ else ⊥ else
    (if k.2 = 0 then ⊤ else checkedCut ((k.2 : ℚ)/k.1) ⊆ᴮ C) ⊓
      (checkedCut (((k.2 : ℚ)+1)/k.1) ⊆ᴮ C)ᶜ

def modelFloorGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  cutLookup floorKey floorWeight

theorem modelFloorGraph_mem (m j : ℕ) (C : bSet B) :
    (floorKey (m,j) C ∈ᴮ modelFloorGraph B) = (C ∈ᴮ roundedCutCarrier B) ⊓ floorWeight (m,j) C := by
  refine cutLookup_mem (floorKey (B := B)) (floorWeight (B := B)) ?_ ?_ ?_ ?_ (m,j) C
  · rintro ⟨n,i⟩
    change bSet.B_ext (fun D : bSet B => if n = 0 then if i = 0 then ⊤ else ⊥ else
      (if i = 0 then ⊤ else checkedCut ((i : ℚ)/n) ⊆ᴮ D) ⊓ (checkedCut (((i : ℚ)+1)/n) ⊆ᴮ D)ᶜ)
    split_ifs <;> first
      | exact bSet.B_ext_const
      | exact bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_neg (h := bSet.B_ext_subset_right))
      | exact bSet.B_ext_inf bSet.B_ext_subset_right (bSet.B_ext_neg (h := bSet.B_ext_subset_right))
  · intro k C D
    exact (bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp le_rfl).1).2
  · rintro ⟨m,j⟩ ⟨n,i⟩ C D h
    have he := bSet.pair_eq_pair_iff.mp (show (floorKey (m,j) C =ᴮ floorKey (n,i) D) ≤ _ from le_rfl)
    by_cases hm : m = n
    · exact he.2.trans_eq (bSet.of_nat_inj' (fun hj => h (Prod.ext hm hj)))
    · exact (bSet.pair_eq_pair_iff.mp he.1).1.trans_eq (bSet.of_nat_inj' hm)
  · intro k C D Γ h
    exact bSet.pair_congr (bSet.pair_congr bSet.bv_refl h) bSet.bv_refl

theorem modelFloorGraph_checked (m j : ℕ) (a : ℚ) :
    (bSet.pair (bSet.pair (bSet.of_nat m) (checkedCut a : bSet B)) (bSet.of_nat j) ∈ᴮ modelFloorGraph B) =
      if ⌊(m : ℚ)*a⌋₊ = j then ⊤ else ⊥ := by
  rw [show bSet.pair (bSet.pair (bSet.of_nat m) (checkedCut a : bSet B)) (bSet.of_nat j) =
    floorKey (m,j) (checkedCut a) from rfl, modelFloorGraph_mem,top_unique (checkedCut_typed a),top_inf_eq]
  by_cases hm : m = 0
  · subst m
    simp [floorWeight,eq_comm (a := j) (b := 0)]
  · have hM : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    by_cases hj : j = 0
    · subst j
      simp only [floorWeight,hm,if_false,if_true,top_inf_eq,checkedCut_subset_checked,Nat.cast_zero,zero_add]
      have he : ⌊(m : ℚ)*a⌋₊ = 0 ↔ ¬ (1 / (m : ℚ)) ≤ a := by
        rw [Nat.floor_eq_zero,not_le,lt_div_iff₀ hM,mul_comm]
      by_cases h : 1 / (m : ℚ) ≤ a
      · simp only [h,if_true,compl_top,if_neg (mt he.mp (not_not_intro h))]
      · simp only [h,if_false,compl_bot,if_pos (he.mpr h)]
    · have he : ⌊(m : ℚ)*a⌋₊ = j ↔ ((j : ℚ)/m ≤ a) ∧ a < ((j : ℚ)+1)/m := by
        rw [Nat.floor_eq_iff' hj,div_le_iff₀ hM,lt_div_iff₀ hM,mul_comm a (m : ℚ)]
      simp only [floorWeight,hm,hj,if_false,checkedCut_subset_checked]
      by_cases hl : (j : ℚ)/m ≤ a <;> by_cases hr : ((j : ℚ)+1)/m ≤ a <;>
        simp [hl,hr,he,not_lt_of_ge,lt_of_not_ge]

private def gridLessKey (k : ℕ × ℚ) (C : bSet B) : bSet B :=
  bSet.pair (bSet.pair (bSet.of_nat k.1) C) (rationalTag k.2)

private def gridLessWeight (k : ℕ × ℚ) (C : bSet B) : B :=
  (checkedCut (1 - k.2 - 1/(k.1 : ℚ)) ⊆ᴮ C)ᶜ

def modelGridLessGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  cutLookup gridLessKey gridLessWeight

theorem modelGridLessGraph_mem (m : ℕ) (q : ℚ) (C : bSet B) :
    (bSet.pair (bSet.pair (bSet.of_nat m) C) (rationalTag q) ∈ᴮ modelGridLessGraph B) =
      (C ∈ᴮ roundedCutCarrier B) ⊓ (checkedCut (1-q-1/(m : ℚ)) ⊆ᴮ C)ᶜ := by
  change (gridLessKey (m,q) C ∈ᴮ cutLookup gridLessKey gridLessWeight) =
    (C ∈ᴮ roundedCutCarrier B) ⊓ gridLessWeight (m,q) C
  apply cutLookup_mem
  · exact fun _ => bSet.B_ext_neg (h := bSet.B_ext_subset_right)
  · intro k C D
    exact (bSet.pair_eq_pair_iff.mp (bSet.pair_eq_pair_iff.mp le_rfl).1).2
  · rintro ⟨m,q⟩ ⟨n,p⟩ C D h
    have he := bSet.pair_eq_pair_iff.mp (show (gridLessKey (m,q) C =ᴮ gridLessKey (n,p) D) ≤ _ from le_rfl)
    by_cases hm : m = n
    · exact he.2.trans_eq (modelRationalNameTag_neq (fun hq => h (Prod.ext hm hq)))
    · exact (bSet.pair_eq_pair_iff.mp he.1).1.trans_eq (bSet.of_nat_inj' hm)
  · intro k C D Γ h
    exact bSet.pair_congr (bSet.pair_congr bSet.bv_refl h) bSet.bv_refl

theorem modelGridLessGraph_checked (m : ℕ) (q a : ℚ) :
    (bSet.pair (bSet.pair (bSet.of_nat m) (checkedCut a : bSet B)) (rationalTag q) ∈ᴮ modelGridLessGraph B) =
      if a + 1/(m : ℚ) < 1-q then ⊤ else ⊥ := by
  rw [modelGridLessGraph_mem,top_unique (checkedCut_typed a),top_inf_eq,checkedCut_subset_checked]
  by_cases h : 1-q-1/(m : ℚ) ≤ a
  · rw [if_pos h,compl_top,if_neg (by linarith)]
  · have hh := lt_of_not_ge h
    rw [if_neg h,compl_bot,if_pos (by linarith)]

#print axioms modelFloorGraph_mem
#print axioms modelFloorGraph_checked
#print axioms modelGridLessGraph_mem
#print axioms modelGridLessGraph_checked

end A4BooleanReal
