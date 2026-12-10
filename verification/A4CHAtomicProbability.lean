import A4CheckedRationals
import A4GeneratedBorel
import Mathlib.Data.Real.Archimedean

/-! Exact finite atomic probability laws in any Boolean-valued model.
The graph evaluates every internal subset, including subsets varying with
the Boolean condition. -/

open Lattice Set
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def groundRatTag (B : Type) [NontrivialCompleteBooleanAlgebra B] (q : ℚ) : bSet B :=
  bSet.check (rationalPSetTag q)

/-- The actual strict rational lower cut of a ground real number. -/
def groundRealCut (B : Type) [NontrivialCompleteBooleanAlgebra B] (a : ℝ) : bSet B :=
  bSet.check'' (fun q : {q : ℚ // (q : ℝ) < a} => groundRatTag B q.val)

def groundRealCarrier (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.check'' (groundRealCut B)

theorem groundRealCut_mem {a : ℝ} : (⊤ : B) ≤ groundRealCut B a ∈ᴮ groundRealCarrier B :=
  bSet.mem_mk' (groundRealCarrier B) a

theorem groundRatTag_ne {a b : ℚ} (h : a ≠ b) : (groundRatTag B a =ᴮ groundRatTag B b) = ⊥ :=
  bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj (Encodable.encode_injective.ne h))

theorem groundRealCut_mem_rat (a : ℝ) (q : ℚ) :
    (groundRatTag B q ∈ᴮ groundRealCut B a) = (if (q:ℝ) < a then ⊤ else ⊥) := by
  rw [groundRealCut,bSet.mem_unfold]
  change (⨆ t : {t : ℚ // (t:ℝ) < a}, (⊤ : B) ⊓
    (groundRatTag B q =ᴮ groundRatTag B t.val)) = _
  simp only [top_inf_eq]
  by_cases h : (q:ℝ) < a
  · rw [if_pos h]
    exact le_antisymm le_top (le_iSup_of_le (⟨q,h⟩ : {t : ℚ // (t:ℝ) < a}) bSet.bv_refl)
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun t => ?_) bot_le
    exact (groundRatTag_ne (B := B) (fun e : q = t.val => h (by simpa only [e] using t.property))).le

theorem groundRealCut_ne {a b : ℝ} (hab : a ≠ b) :
    (groundRealCut B a =ᴮ groundRealCut B b) = ⊥ := by
  have step {a b : ℝ} (h : a < b) : (groundRealCut B a =ᴮ groundRealCut B b) ≤ ⊥ := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    have hT : (groundRatTag B q ∈ᴮ groundRealCut B b) = ⊤ :=
      (groundRealCut_mem_rat (B := B) b q).trans (if_pos hq')
    have hF : (groundRatTag B q ∈ᴮ groundRealCut B a) = ⊥ :=
      (groundRealCut_mem_rat (B := B) a q).trans (if_neg (not_lt_of_ge hq.le))
    exact (bSet.mem_congr bSet.bv_refl (bSet.bv_symm le_rfl) (le_top.trans_eq hT.symm)).trans_eq hF
  apply le_antisymm _ bot_le
  exact (lt_or_gt_of_ne hab).elim step (fun h => (bSet.bv_symm le_rfl).trans (step h))

private theorem finInf_succ {n : ℕ} (f : Fin (n+1) → B) :
    (⨅ j, f j) = f 0 ⊓ ⨅ j : Fin n, f j.succ := by
  apply le_antisymm
  · exact le_inf (iInf_le f 0) (le_iInf fun j => iInf_le f j.succ)
  · apply le_iInf
    intro j
    induction j using Fin.cases with
    | zero => exact inf_le_left
    | succ j => exact inf_le_right.trans (iInf_le _ j)

/-- Distributing finitely many alternatives over their possible joint
choices does not require the Boolean algebra to be atomic. -/
theorem finite_choice_cover {n : ℕ} {J : Fin n → Type u}
    (f : ∀ j, J j → B) :
    (⨅ j, ⨆ a, f j a) ≤ ⨆ g : (∀ j, J j), ⨅ j, f j (g j) := by
  induction n with
  | zero =>
    exact le_iSup_of_le (fun i : Fin 0 => Fin.elim0 i : ∀ i, J i) (le_iInf fun i => Fin.elim0 i)
  | succ n ih =>
    rw [finInf_succ]
    refine (inf_le_inf_left _ (ih (fun (j : Fin n) => f j.succ))).trans ?_
    rw [iSup_inf_eq']
    apply iSup_le
    intro x
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le (Fin.cons x p)
    rw [finInf_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,le_refl]

variable {F : Type}

def atomicCarrier (x : F → bSet B) : bSet B :=
  bSet.check'' x

def atomicSubset (x : F → bSet B) (mask : F → Bool) : bSet B :=
  bSet.check'' (fun i : {i : F // mask i = true} => x i.val)

def atomicPattern (x : F → bSet B) (U : bSet B) (mask : F → Bool) : B :=
  ⨅ i : F, if mask i then (x i ∈ᴮ U) else (x i ∈ᴮ U)ᶜ

theorem atomicSubset_mem (x : F → bSet B) (mask : F → Bool) (z : bSet B) :
    (z ∈ᴮ atomicSubset x mask) = ⨆ i : {i : F // mask i = true}, (z =ᴮ x i.val) := by
  rw [atomicSubset,bSet.mem_unfold]
  change (⨆ i : {i : F // mask i = true}, (⊤ : B) ⊓ (z =ᴮ x i.val)) = _
  simp only [top_inf_eq]

theorem atomicCarrier_mem (x : F → bSet B) (z : bSet B) :
    (z ∈ᴮ atomicCarrier x) = ⨆ i : F, (z =ᴮ x i) := by
  rw [atomicCarrier,bSet.mem_unfold]
  change (⨆ i : F, (⊤ : B) ⊓ (z =ᴮ x i)) = _
  simp only [top_inf_eq]

theorem atomicSubset_sub (x : F → bSet B) (mask : F → Bool) :
    (⊤ : B) ≤ atomicSubset x mask ⊆ᴮ atomicCarrier x := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction,top_inf_eq,atomicSubset_mem,atomicCarrier_mem]
  refine iSup_le (fun i : {i : F // mask i = true} => le_iSup (fun j => z =ᴮ x j) i.val)

theorem atomicSubset_mem_atom (x : F → bSet B)
    (hSep : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥) (mask : F → Bool) (i : F) :
    (x i ∈ᴮ atomicSubset x mask) = if mask i then ⊤ else ⊥ := by
  rw [atomicSubset_mem]
  by_cases hi : mask i = true
  · rw [if_pos hi]
    exact le_antisymm le_top (le_iSup_of_le ⟨i,hi⟩ bSet.bv_refl)
  · rw [if_neg hi]
    exact le_antisymm (iSup_le (fun j => (hSep i j.val (fun h => hi (h.symm ▸ j.property))).le)) bot_le

theorem atomicPatterns_cover [Fintype F] (x : F → bSet B) (U : bSet B) :
    (⊤ : B) ≤ ⨆ mask : F → Bool, atomicPattern x U mask := by
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let f (i : F) (b : Bool) : B := if b then (x i ∈ᴮ U) else (x i ∈ᴮ U)ᶜ
  have ht (i : F) : (⊤ : B) ≤ ⨆ b : Bool, f i b := by
    rw [iSup_bool_eq]
    exact (sup_compl_eq_top (x := (x i ∈ᴮ U))).ge
  refine ((le_iInf (fun j => ht (e j))).trans (finite_choice_cover (f ∘ e))).trans ?_
  apply iSup_le
  intro mask
  apply le_iSup_of_le (mask ∘ e.symm)
  unfold atomicPattern
  apply le_iInf
  intro i
  have h := iInf_le (fun j => f (e j) (mask j)) (e.symm i)
  simpa only [Equiv.apply_symm_apply,Function.comp_apply] using h

theorem atomicSet_name_of_pattern (x : F → bSet B) (U : bSet B) (mask : F → Bool) {Γ : B}
    (hSub : Γ ≤ U ⊆ᴮ atomicCarrier x) (hPattern : Γ ≤ atomicPattern x U mask) :
    Γ ≤ U =ᴮ atomicSubset x mask := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    let Δ := Γ ⊓ (z ∈ᴮ U)
    have hZ : Δ ≤ z ∈ᴮ atomicCarrier x := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    rw [atomicCarrier_mem] at hZ
    refine (le_inf le_rfl hZ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    by_cases hi : mask i = true
    · rw [atomicSubset_mem]
      exact le_iSup_of_le (⟨i,hi⟩ : {i : F // mask i = true}) inf_le_right
    · have hFalse : Δ ⊓ (z =ᴮ x i) ≤ (x i ∈ᴮ U)ᶜ := by
        have hP : Δ ⊓ (z =ᴮ x i) ≤ if mask i then (x i ∈ᴮ U) else (x i ∈ᴮ U)ᶜ :=
          inf_le_left.trans (inf_le_left.trans (hPattern.trans (iInf_le _ i)))
        simpa only [if_neg hi] using hP
      have hTrue : Δ ⊓ (z =ᴮ x i) ≤ x i ∈ᴮ U :=
        bSet.mem_congr inf_le_right bSet.bv_refl (inf_le_left.trans (inf_le_right : Δ ≤ z ∈ᴮ U))
      exact ((le_inf hTrue hFalse).trans inf_compl_eq_bot.le).trans bot_le
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,atomicSubset_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    have hi := hPattern.trans (iInf_le _ i.val)
    rw [if_pos i.property] at hi
    exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl (inf_le_left.trans hi)

theorem atomicSubset_ne (x : F → bSet B) (hSep : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥)
    {a b : F → Bool} (h : a ≠ b) :
    (atomicSubset x a =ᴮ atomicSubset x b) = ⊥ := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun h' => h (funext h'))
  have ha := atomicSubset_mem_atom x hSep a i
  have hb := atomicSubset_mem_atom x hSep b i
  have step {S T : bSet B} (hS : (x i ∈ᴮ S) = ⊤) (hT : (x i ∈ᴮ T) = ⊥) :
      (S =ᴮ T) ≤ ⊥ :=
    (bSet.mem_congr bSet.bv_refl le_rfl (le_top.trans_eq hS.symm)).trans_eq hT
  apply le_antisymm _ bot_le
  cases hA : a i <;> cases hB : b i
  · exact (hi (by rw [hA,hB])).elim
  · exact (bSet.bv_symm le_rfl).trans (step (by simpa [hB] using hb) (by simpa [hA] using ha))
  · exact step (by simpa [hA] using ha) (by simpa [hB] using hb)
  · exact (hi (by rw [hA,hB])).elim

variable [Fintype F]

def atomicMass (w : F → ℝ) (mask : F → Bool) : ℝ :=
  ∑ i, if mask i then w i else 0

/-- The exact atomic law, as a graph between named sets and real cuts. -/
def atomicProbabilityGraph (x : F → bSet B) (w : F → ℝ) : bSet B :=
  bSet.check'' (fun mask : F → Bool => bSet.pair (atomicSubset x mask) (groundRealCut B (atomicMass w mask)))

theorem atomicProbabilityGraph_mem_mask (x : F → bSet B) (w : F → ℝ) (mask : F → Bool) :
    (⊤ : B) ≤ bSet.pair (atomicSubset x mask) (groundRealCut B (atomicMass w mask)) ∈ᴮ atomicProbabilityGraph x w :=
  bSet.mem_mk' (atomicProbabilityGraph x w) mask

theorem atomicProbabilityGraph_mem_value (x : F → bSet B) (w : F → ℝ) (z : bSet B) :
    (z ∈ᴮ atomicProbabilityGraph x w) =
      ⨆ mask : F → Bool, (z =ᴮ bSet.pair (atomicSubset x mask) (groundRealCut B (atomicMass w mask))) := by
  rw [atomicProbabilityGraph,bSet.mem_unfold]
  change (⨆ mask : F → Bool, (⊤ : B) ⊓
    (z =ᴮ bSet.pair (atomicSubset x mask) (groundRealCut B (atomicMass w mask)))) = _
  simp only [top_inf_eq]

theorem atomicProbabilityGraph_is_func (x : F → bSet B) (w : F → ℝ)
    (hSep : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥) :
    (⊤ : B) ≤ bSet.is_func (atomicProbabilityGraph x w) := by
  apply le_iInf; intro s
  apply le_iInf; intro t
  apply le_iInf; intro p
  apply le_iInf; intro q
  rw [← deduction,top_inf_eq,← deduction,atomicProbabilityGraph_mem_value,atomicProbabilityGraph_mem_value]
  rw [iSup_inf_eq',iSup_inf_eq']
  apply iSup_le
  intro a
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro b
  have ha := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_left :
    (((bSet.pair s p =ᴮ bSet.pair (atomicSubset x a) (groundRealCut B (atomicMass w a))) ⊓
      (bSet.pair t q =ᴮ bSet.pair (atomicSubset x b) (groundRealCut B (atomicMass w b)))) ⊓ (s =ᴮ t)) ≤ _)
  have hb := bSet.pair_eq_pair_iff.mp (inf_le_left.trans inf_le_right :
    (((bSet.pair s p =ᴮ bSet.pair (atomicSubset x a) (groundRealCut B (atomicMass w a))) ⊓
      (bSet.pair t q =ᴮ bSet.pair (atomicSubset x b) (groundRealCut B (atomicMass w b)))) ⊓ (s =ᴮ t)) ≤ _)
  by_cases hab : a = b
  · subst b
    exact bSet.bv_trans ha.2 (bSet.bv_symm hb.2)
  · exact ((bSet.bv_trans (bSet.bv_symm ha.1) (bSet.bv_trans inf_le_right hb.1)).trans_eq
      (atomicSubset_ne x hSep hab)).trans bot_le

/-- Internally the atomic graph is defined on the entire powerset of the
carrier and returns the usual finite probability sum. -/
theorem atomicProbabilityGraph_is_function (x : F → bSet B) (w : F → ℝ)
    (hSep : ∀ i j, i ≠ j → (x i =ᴮ x j) = ⊥) :
    (⊤ : B) ≤ bSet.is_function (bSet.bv_powerset (atomicCarrier x)) (groundRealCarrier B)
      (atomicProbabilityGraph x w) := by
  refine le_inf (le_inf (atomicProbabilityGraph_is_func x w hSep) ?_) ?_
  · apply le_iInf
    intro U
    rw [← deduction,top_inf_eq]
    let Γ := (U ∈ᴮ bSet.bv_powerset (atomicCarrier x))
    refine (le_inf le_rfl (le_top.trans (atomicPatterns_cover x U))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro mask
    let Δ := Γ ⊓ atomicPattern x U mask
    have hSub : Δ ≤ U ⊆ᴮ atomicCarrier x := bSet.bv_powerset_spec.mpr inf_le_left
    have hEq := atomicSet_name_of_pattern x U mask hSub (inf_le_right : Δ ≤ atomicPattern x U mask)
    refine le_iSup_of_le (groundRealCut B (atomicMass w mask)) (le_inf (le_top.trans groundRealCut_mem) ?_)
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hEq) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (atomicProbabilityGraph_mem_mask x w mask))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,top_inf_eq,atomicProbabilityGraph_mem_value]
    apply iSup_le
    intro mask
    exact bSet.mem_congr (bSet.bv_symm le_rfl) bSet.bv_refl
      (bSet.prod_mem (le_top.trans (bSet.bv_powerset_spec.mp (atomicSubset_sub x mask))) (le_top.trans groundRealCut_mem))

theorem atomicProbabilityGraph_forces_mass (x : F → bSet B) (w : F → ℝ)
    {Γ : B} {U : bSet B} (mask : F → Bool)
    (hSub : Γ ≤ U ⊆ᴮ atomicCarrier x) (hPat : Γ ≤ atomicPattern x U mask) :
    Γ ≤ bSet.pair U (groundRealCut B (atomicMass w mask)) ∈ᴮ atomicProbabilityGraph x w :=
  bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (atomicSet_name_of_pattern x U mask hSub hPat)) bSet.bv_refl)
    bSet.bv_refl (le_top.trans (atomicProbabilityGraph_mem_mask x w mask))

#print axioms groundRealCut_ne
#print axioms atomicProbabilityGraph_is_function
#print axioms atomicProbabilityGraph_forces_mass

end A4CH
