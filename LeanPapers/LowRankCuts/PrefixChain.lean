import LeanPapers.LowRankCuts.Basic

/-!
Executable evaluation of the stored rational maps of Algorithm 1. The
predecessor vector is computed once per level and shared by all coordinates.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def rationalBit (b : Bool) : ℚ := if b then 1 else -1

/-- A step extends the preceding feature vector by tensoring with `(1, x_j)`,
then applies its stored rectangular map. -/
inductive PrefixChain : ℕ → ℕ → Type
  | start : PrefixChain 0 1
  | extend {n r k : ℕ} (earlier : PrefixChain n r)
      (keep : Matrix (Fin r × Bool) (Fin k) ℚ) : PrefixChain (n + 1) k

def PrefixChain.features : {n r : ℕ} → PrefixChain n r → Cube (Fin n) → Vector ℚ r
  | _, _, .start, _ => Vector.ofFn (fun _ => 1)
  | _, _, .extend earlier keep, x =>
    let prev := earlier.features (fun j => x j.castSucc)
    let b := rationalBit (x (Fin.last _))
    Vector.ofFn fun m => ∑ i, prev.get i * (keep (i, false) m + b * keep (i, true) m)

structure WeakPrefixProgram (n : ℕ) where
  rank : ℕ
  chain : PrefixChain n rank
  coeff : Vector ℚ rank

def rationalClip (u : ℚ) : ℚ := max (-1) (min 1 u)

def WeakPrefixProgram.evaluate {n : ℕ} (p : WeakPrefixProgram n) (x : Cube (Fin n)) : ℚ :=
  let features := p.chain.features x
  rationalClip ((∑ i, p.coeff.get i * features.get i) / 2)

theorem WeakPrefixProgram.evaluate_bounds {n : ℕ} (p : WeakPrefixProgram n) (x : Cube (Fin n)) :
    -1 ≤ p.evaluate x ∧ p.evaluate x ≤ 1 := by
  unfold WeakPrefixProgram.evaluate rationalClip
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private def oneBitProgram : WeakPrefixProgram 1 where
  rank := 1
  chain := .extend .start (fun i _ => if i.2 then 2 else 0)
  coeff := Vector.ofFn (fun _ => 1)

#guard oneBitProgram.evaluate (fun _ => true) == 1

#guard oneBitProgram.evaluate (fun _ => false) == -1

end LeanPapers.LowRankCuts
