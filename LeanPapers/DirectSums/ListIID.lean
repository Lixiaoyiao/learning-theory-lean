import LeanPapers.DirectSums.ListPAC
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Indexed iid sampling and its leave-one-out marginal law. -/

namespace LeanPapers.DirectSums.Lists

open scoped ENNReal

variable {R : Type*}

noncomputable section

/-- The same ordered iid training law, represented by an indexed tuple. -/
def indexedLaw (p : PMF R) : (n : ℕ) → PMF (Fin n → R)
  | 0 => PMF.pure Fin.elim0
  | n+1 => p.bind (fun a => (indexedLaw p n).map (fun s => Fin.cons a s))

theorem indexedLaw_ofFn (p : PMF R) (n : ℕ) :
    (indexedLaw p n).map List.ofFn = trainingLaw p n := by
  induction n with
  | zero => simp [indexedLaw,trainingLaw,PMF.pure_map,List.ofFn_zero]
  | succ n ih =>
    rw [indexedLaw,trainingLaw,PMF.map_bind]
    congr 1
    funext a
    rw [← ih,PMF.map_comp,PMF.map_comp]
    congr 1
    funext s
    simp [List.ofFn_succ]

theorem indexedLaw_support (p : PMF R) {n : ℕ} {s : Fin n → R}
    (hs : s ∈ (indexedLaw p n).support) : ∀ i, s i ∈ p.support := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have hs' : s ∈ (p.bind (fun a => (indexedLaw p n).map (fun u => Fin.cons a u))).support := hs
    obtain ⟨a,ha,ha'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs'
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha'
    refine Fin.cases ?_ (fun i => ?_)
    · simpa using ha
    · simpa using ih hu i

/-- Extract one coordinate and retain all others in their original order. -/
def splitRecord {n : ℕ} (i : Fin (n+1)) (s : Fin (n+1) → R) : (Fin n → R) × R :=
  (s ∘ i.succAbove,s i)

private theorem splitRecord_zero {n : ℕ} (a : R) (s : Fin n → R) :
    splitRecord (0 : Fin (n+1)) (Fin.cons a s) = (s,a) := by
  ext i <;> simp [splitRecord,Function.comp_def]

private theorem splitRecord_succ {n : ℕ} (i : Fin (n+1)) (a : R) (s : Fin (n+1) → R) :
    splitRecord i.succ (Fin.cons a s) = (Fin.cons a (splitRecord i s).1,(splitRecord i s).2) := by
  apply Prod.ext
  · funext j
    refine Fin.cases ?_ (fun t => ?_) j
    · have hj : i.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero _
      simp [splitRecord,Function.comp_def,hj]
    · simp [splitRecord,Function.comp_def]
  · simp [splitRecord]

theorem indexedLaw_split_tuple (p : PMF R) {n : ℕ} (i : Fin (n+1)) :
    (indexedLaw p (n+1)).map (splitRecord i) =
      (indexedLaw p n).bind (fun s => p.map (fun a => (s,a))) := by
  have atZero (n : ℕ) :
      (indexedLaw p (n+1)).map (splitRecord (0 : Fin (n+1))) =
        (indexedLaw p n).bind (fun s => p.map (fun a => (s,a))) := by
    rw [indexedLaw,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,splitRecord_zero]
    simp only [PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  induction n with
  | zero =>
    rw [Fin.eq_zero i]
    exact atZero _
  | succ n ih =>
    refine Fin.cases (atZero _) (fun j => ?_) i
    rw [indexedLaw,PMF.map_bind]
    have hcomp (a : R) : (splitRecord j.succ ∘ fun s => Fin.cons a s) =
        (fun (v : (Fin n → R) × R) => (Fin.cons a v.1,v.2)) ∘ splitRecord j :=
      funext fun s => splitRecord_succ j a s
    simp only [PMF.map_comp,hcomp]
    simp_rw [← PMF.map_comp (splitRecord j), ih j, PMF.map_bind, PMF.map_comp]
    rw [indexedLaw,PMF.bind_bind]
    simp only [PMF.bind_map,Function.comp_def]

/-- Removing any index from an iid tuple gives an iid training sample and
an independent test record, with the original order of the remaining records. -/
theorem indexedLaw_split (p : PMF R) {n : ℕ} (i : Fin (n+1)) :
    (indexedLaw p (n+1)).map (fun s => (List.ofFn (s ∘ i.succAbove),s i)) =
      experiment p n := by
  let toList (v : (Fin n → R) × R) := (List.ofFn v.1,v.2)
  change (indexedLaw p (n+1)).map (toList ∘ splitRecord i) = _
  rw [← PMF.map_comp, indexedLaw_split_tuple]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,toList]
  rw [experiment, ← indexedLaw_ofFn, PMF.bind_map]
  rfl

end

end LeanPapers.DirectSums.Lists
