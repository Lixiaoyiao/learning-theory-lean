import LeanPapers.DirectSums.Graph
import LeanPapers.DirectSums.GraphQuadraticDesign
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A deterministic logarithmic lower bound for graph dimension under powers. -/

namespace LeanPapers.DirectSums

noncomputable section

open scoped BigOperators

/-- The zero function and point indicators, independently on each of (d)
disjoint copies of a countable input set. -/
def blockPointIndicators (d : ℕ) : Set ((Fin d × ℕ) → Bool) :=
  { f | ∃ marker : Fin d → Option ℕ,
      ∀ j k, f (j,k) = decide (marker j = some k) }

theorem blockPointIndicators_hasGraphDim (d : ℕ) : HasGraphDim (blockPointIndicators d) d := by
  classical
  constructor
  · refine ⟨fun j => (j,0),fun _ => true,fun w => ?_⟩
    let marker (j : Fin d) : Option ℕ := if w j then some 0 else none
    refine ⟨fun p => decide (marker p.1 = some p.2),⟨marker,fun _ _ => rfl⟩,fun j => ?_⟩
    cases hw : w j <;> simp [marker,hw]
  · intro m x hx
    have hi := hx.injective
    obtain ⟨y,hy⟩ := hx
    obtain ⟨f,⟨marker,hMarker⟩,hFit⟩ := hy y
    have hTrue (i : Fin m) : f (x i) = true := by
      have h := hFit i
      cases hyi : y i <;> cases hfi : f (x i) <;> simp_all
    have hInj : Function.Injective (fun i => (x i).1) := by
      intro i j hij
      have he (k : Fin m) : marker (x k).1 = some (x k).2 := by
        have h := hTrue k
        change f ((x k).1,(x k).2) = true at h
        rwa [hMarker,decide_eq_true_iff] at h
      change (x i).1 = (x j).1 at hij
      apply hi
      refine Prod.ext hij (Option.some.inj ((he i).symm.trans ?_))
      rw [hij]
      exact he j
    simpa using Fintype.card_le_of_injective _ hInj

private theorem graphShatters_blockPointIndicators_quadratic
    {K : Type} [Field K] [Fintype K] {d u t r : ℕ}
    (groups : Fin u ↪ K × K) (patterns : (Fin t → Bool) ≃ K)
    (factor : (K × K) ↪ Fin r) (hG : 4*u ≤ Fintype.card K * Fintype.card K) :
    ∃ x : Fin d × (Fin u × Fin t) → (Fin r → Fin d × ℕ),
      GraphShatters (natProduct (fun _ : Fin r => blockPointIndicators d)) x := by
  classical
  let color (g : Fin u) (a : K × K) := patterns.symm (quadraticColor (groups g) a)
  let x (row : Fin d × (Fin u × Fin t)) (a : K × K) : Fin d × ℕ :=
    (row.1,if color row.2.1 a row.2.2 then row.2.1.val+1 else 0)
  let data (row : Fin d × (Fin u × Fin t)) (a : Fin r) : Fin d × ℕ :=
    if h : ∃ b, factor b = a then x row h.choose else (row.1,0)
  have hdata (row : Fin d × (Fin u × Fin t)) (a : K × K) : data row (factor a) = x row a := by
    have h : ∃ b, factor b = factor a := ⟨a,rfl⟩
    dsimp only [data]
    rw [dif_pos h,factor.injective h.choose_spec]
  have hfirst (row : Fin d × (Fin u × Fin t)) (a : Fin r) : (data row a).1 = row.1 := by
    unfold data
    split <;> rfl
  refine ⟨data,fun _ _ => false,fun w => ?_⟩
  let c (j : Fin d) (g : Fin u) := patterns (fun i => !(w (j,g,i)))
  have hG' : 4 * Fintype.card (Fin u) ≤ Fintype.card K * Fintype.card K := by simpa using hG
  choose take hTake using fun j => quadratic_color_distinct_representatives groups (c j) hG'
  let use (j : Fin d) : Fin u ↪ Fin r := (take j).trans factor
  let marker (a : Fin r) (j : Fin d) : Option ℕ :=
    if h : ∃ g, use j g = a then some (h.choose.val+1) else none
  have hmark (a : Fin r) (j : Fin d) (g : Fin u) :
      marker a j = some (g.val+1) ↔ use j g = a := by
    unfold marker
    split
    · rename_i he
      constructor
      · intro hh
        have hv := Option.some.inj hh
        obtain rfl : he.choose = g := Fin.ext (Nat.succ.inj hv)
        exact he.choose_spec
      · intro hh
        rw [(use j).injective (he.choose_spec.trans hh.symm)]
    · rename_i hn
      exact ⟨fun hh => by simp at hh,fun ha => False.elim (hn ⟨g,ha⟩)⟩
  have hzero (a : Fin r) (j : Fin d) : marker a j ≠ some 0 := by
    unfold marker
    split <;> simp
  let f (p : Fin r → Fin d × ℕ) (a : Fin r) : Bool :=
    decide (marker a (p a).1 = some (p a).2)
  refine ⟨f,?_,fun row => ?_⟩
  · exact ⟨fun a p => decide (marker a p.1 = some p.2),
      fun a => ⟨marker a,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨j,g,i⟩ := row
  have hcolor : color g (take j g) i = !(w (j,g,i)) := by
    unfold color
    rw [hTake]
    dsimp only [c]
    rw [Equiv.symm_apply_apply]
  refine ⟨?_,?_⟩
  · intro h
    have ha := congrFun h (use j g)
    have hdat : data (j,g,i) (use j g) = x (j,g,i) (take j g) := hdata _ _
    have hv : marker (use j g) j = some (g.val+1) := (hmark _ _ _).mpr rfl
    change decide (marker (use j g) (data (j,g,i) (use j g)).1 =
      some (data (j,g,i) (use j g)).2) = false at ha
    have hneg := of_decide_eq_false ha
    rw [hdat] at hneg
    dsimp only [x] at hneg
    rw [hcolor,hv] at hneg
    cases hw : w (j,g,i)
    · simp [hw] at hneg
    · rfl
  · intro hw
    funext a
    change decide (marker a (data (j,g,i) a).1 = some (data (j,g,i) a).2) = false
    rw [hfirst,decide_eq_false_iff_not]
    by_cases ha : ∃ b, factor b = a
    · obtain ⟨b,rfl⟩ := ha
      rw [hdata]
      change marker (factor b) j ≠ some (if color g b i then g.val+1 else 0)
      split
      · intro hh
        have he : use j g = factor b := (hmark _ _ _).mp hh
        have hb : take j g = b := factor.injective he
        subst b
        simp [hcolor,hw] at *
      · exact hzero _ _
    · dsimp only [data]
      rw [dif_neg ha]
      exact hzero _ _

/-- At every power with at least (4^{s+1}) factors, the same dimension-(d)
binary class graph-shatters (d,4^s(s+1)) inputs. -/
theorem graph_log_lower_dyadic (d s r : ℕ) (hr : 4^(s+1) ≤ r) :
    ∃ x : Fin (d*(4^s*(s+1))) → (Fin r → Fin d × ℕ),
      GraphShatters (natProduct (fun _ : Fin r => blockPointIndicators d)) x := by
  classical
  let K := GaloisField 2 (s+1)
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2^(s+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (s+1) (by omega)
  have hSquare : Fintype.card (K × K) = 4^(s+1) := by
    rw [Fintype.card_prod,hK,← mul_pow]
    rfl
  have hBudget : 4*4^s ≤ Fintype.card K * Fintype.card K := by
    rw [← Fintype.card_prod,hSquare,pow_succ,mul_comm (4:ℕ)]
  let e := Fintype.equivFinOfCardEq hSquare
  let groups : Fin (4^s) ↪ K × K :=
    ⟨fun z => e.symm (z.castLE (by have := pow_succ 4 s; omega)),
      fun _ _ h => Fin.castLE_injective _ (e.symm.injective h)⟩
  let patterns : (Fin (s+1) → Bool) ≃ K :=
    (Fintype.equivFinOfCardEq (by simp)).trans (Fintype.equivFinOfCardEq hK).symm
  let factor : K × K ↪ Fin r := e.toEmbedding.trans ⟨Fin.castLE hr,Fin.castLE_injective _⟩
  obtain ⟨x,hx⟩ := graphShatters_blockPointIndicators_quadratic groups patterns factor hBudget
    (d := d)
  let index : (Fin d × (Fin (4^s) × Fin (s+1))) ≃ Fin (d*(4^s*(s+1))) :=
    Fintype.equivFinOfCardEq (by simp)
  obtain ⟨y,hy⟩ := hx
  refine ⟨x ∘ index.symm,y ∘ index.symm,fun b => ?_⟩
  obtain ⟨f,hf,hFit⟩ := hy (b ∘ index)
  exact ⟨f,hf,fun i => by simpa [Function.comp_def] using hFit (index.symm i)⟩


/-- One fixed binary class of each graph dimension attains the order
of the graph product upper bound for all powers of size at least four. -/
theorem graph_log_lower_uniform (d r : ℕ) (hr : 4 ≤ r) :
    ∃ m : ℕ, ∃ x : Fin m → (Fin r → Fin d × ℕ),
      GraphShatters (natProduct (fun _ : Fin r => blockPointIndicators d)) x ∧
      (d : ℝ) * (r : ℝ) * Real.log (2 * (r : ℝ)) ≤ 112 * (m : ℝ) := by
  let s := Nat.log 4 r - 1
  have hn : 1 ≤ Nat.log 4 r :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hr)
  have he : Nat.log 4 r = s+1 := by dsimp only [s]; omega
  have hl : 4^(s+1) ≤ r := by
    rw [← he]
    exact Nat.pow_log_le_self _ (by omega)
  have hu : r ≤ 4^(s+2) := by
    have h := Nat.lt_pow_succ_log_self (b := 4) (by decide) r
    rw [he] at h
    exact h.le
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have huR : (r : ℝ) ≤ (4 : ℝ)^(s+2) := by exact_mod_cast hu
  have hBound : (r : ℝ) ≤ 16*(4 : ℝ)^s := by
    convert huR using 1
    rw [show s+2 = s+1+1 by omega,pow_succ,pow_succ]
    ring
  have hLog2 : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
  have hLog4 : Real.log 4 ≤ 3 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans_eq (by norm_num)
  have hLog : Real.log (2*(r : ℝ)) ≤ 7*((s : ℝ)+1) := by
    have h := Real.log_le_log hrR huR
    rw [Real.log_pow] at h
    have hmul := mul_le_mul_of_nonneg_left hLog4
      (by positivity : (0 : ℝ) ≤ ((s+2 : ℕ) : ℝ))
    rw [Real.log_mul (by norm_num) hrR.ne']
    push_cast at h hmul
    linarith [Nat.cast_nonneg (α := ℝ) s]
  obtain ⟨x,hx⟩ := graph_log_lower_dyadic d s r hl
  refine ⟨_,x,hx,?_⟩
  calc
    _ ≤ (d : ℝ)*(r : ℝ)*(7*((s : ℝ)+1)) := by gcongr
    _ ≤ (d : ℝ)*(16*(4 : ℝ)^s)*(7*((s : ℝ)+1)) := by gcongr
    _ = _ := by push_cast; ring

end

end LeanPapers.DirectSums
