import LeanPapers.DirectSums.Risk.MeasurableForwardGame
import LeanPapers.DirectSums.Risk.PoolPathStatistics

/-! Padded finite slot alphabets leave the game value unchanged when every
inactive outcome is interpreted as neutral. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Neutral padding neither increases nor decreases the one-stage value. -/
theorem stageValue_neutralPadding_eq (active : A → Bool) (default : {a // active a = true})
    (u : Option A → ℝ) :
    stageValue (fun a => u (a.filter active)) =
      stageValue (fun a : Option {b // active b = true} => u (a.map Subtype.val)) := by
  classical
  let S := {a // active a = true}
  letI : Nonempty S := ⟨default⟩
  let full (a : Option A) := u (a.filter active)
  let trim (a : Option S) := u (a.map Subtype.val)
  apply le_antisymm
  · obtain ⟨p,hP⟩ := stageValue_achieved trim
    let pFull := p.map (Subtype.val : S → A)
    have hMass (b : S) : pFull.mass b.val = p.mass b :=
      Law.mass_map_inj p Subtype.val Subtype.val_injective b
    obtain ⟨a,ha⟩ := stageValue_le_any_rule full pFull
    apply ha.trans
    cases a with
    | none => exact hP none
    | some b =>
      by_cases hb : active b = true
      · let b' : S := ⟨b,hb⟩
        have hMb := hMass b'
        change pFull.mass b = p.mass b' at hMb
        simpa only [full,Option.filter_some,hb,if_true,stageCharge,Option.elim_some,hMb,trim,
          Option.map_some,b'] using hP (some b')
      · have hb' : active b = false := Bool.eq_false_of_not_eq_true hb
        change full (some b) - pFull.mass b ≤ stageValue trim
        have he : full (some b) = trim none := by
          simp only [full,trim,Option.filter_some_neg hb',Option.map_none]
        rw [he]
        exact (sub_le_self _ (pFull.mass_nonneg b)).trans (neutral_le_stageValue trim)
  · obtain ⟨p,hP⟩ := stageValue_achieved full
    let restrict (a : A) : S := if h : active a = true then ⟨a,h⟩ else default
    let pTrim := p.map restrict
    have hMass (b : S) : p.mass b.val ≤ pTrim.mass b := by
      have hb : restrict b.val = b := by
        apply Subtype.ext
        simp only [restrict,dif_pos b.property]
      calc
        _ = (if restrict b.val = b then p.mass b.val else 0) := (if_pos hb).symm
        _ ≤ ∑ a : A, if restrict a = b then p.mass a else 0 :=
          Finset.single_le_sum (f := fun a => if restrict a = b then p.mass a else 0)
            (fun a _ => by
              change 0 ≤ if restrict a = b then p.mass a else 0
              split <;> simp [p.mass_nonneg]) (Finset.mem_univ b.val)
        _ = _ := by
          simp only [pTrim,Law.map]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : restrict a = b <;> simp [ha]
    obtain ⟨a,ha⟩ := stageValue_le_any_rule trim pTrim
    apply ha.trans
    cases a with
    | none => exact hP none
    | some b =>
      have he : full (some b.val) = trim (some b) := by
        simp only [full,trim,Option.filter_some_pos b.property,Option.map_some]
      change trim (some b) - pTrim.mass b ≤ stageValue full
      exact (sub_le_sub_left (hMass b) _).trans (by simpa only [stageCharge,Option.elim_some,he] using hP (some b.val))

/-- Delete inactive slots from the revealed path. -/
def neutralizePath {m : ℕ} (active : Fin m → A → Bool) (ys : Fin m → Option A) : Fin m → Option A :=
  fun i => (ys i).filter (active i)

/-- The sequential game whose ordinary actions are exactly the active slots. -/
def activeAlphabetGame (A : Type*) [Fintype A] :
    (m : ℕ) → (active : Fin m → A → Bool) → (∀ i, ∃ a, active i a = true) →
      ((Fin m → Option A) → ℝ) → SequentialGame
  | 0, _, _, V => .terminal (V Fin.elim0)
  | m+1, active, hA, V =>
    letI : Nonempty {a // active 0 a = true} := ⟨⟨Classical.choose (hA 0),Classical.choose_spec (hA 0)⟩⟩
    .stage {a // active 0 a = true} (fun a =>
      activeAlphabetGame A m (Fin.tail active) (fun i => hA i.succ)
        (fun path => V (Fin.cons (a.map Subtype.val) path)))

/-- The full finite-slot tree with inactive outcomes made neutral has
exactly the value of the positionwise smaller active-alphabet tree. -/
theorem fixedAlphabetGame_neutralPadding_value_eq (m : ℕ)
    (active : Fin m → A → Bool) (hA : ∀ i, ∃ a, active i a = true)
    (V : (Fin m → Option A) → ℝ) :
    (fixedAlphabetGame A m (fun ys => V (neutralizePath active ys))).value =
      (activeAlphabetGame A m active hA V).value := by
  induction m with
  | zero =>
    have he : neutralizePath active Fin.elim0 = Fin.elim0 := funext (fun i => i.elim0)
    simp only [fixedAlphabetGame,activeAlphabetGame,SequentialGame.value,he]
  | succ m ih =>
    let U (a : Option A) (ys : Fin m → Option A) := V (Fin.cons a ys)
    let child (a : Option A) :=
      (activeAlphabetGame A m (Fin.tail active) (fun i => hA i.succ) (U a)).value
    have hPath (a : Option A) (ys : Fin m → Option A) :
        neutralizePath active (Fin.cons a ys) = Fin.cons (a.filter (active 0))
          (neutralizePath (Fin.tail active) ys) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [neutralizePath,Fin.cons_zero]
      · simp only [neutralizePath,Fin.cons_succ,Fin.tail_def]
    have hChild (a : Option A) :
        (fixedAlphabetGame A m (fun ys => V (neutralizePath active (Fin.cons a ys)))).value =
          child (a.filter (active 0)) := by
      simp_rw [hPath]
      exact ih (Fin.tail active) (fun i => hA i.succ) (U (a.filter (active 0)))
    let d : {a // active 0 a = true} := ⟨Classical.choose (hA 0),Classical.choose_spec (hA 0)⟩
    change stageValue (fun a => (fixedAlphabetGame A m (fun ys =>
      V (neutralizePath active (Fin.cons a ys)))).value) = _
    rw [funext hChild]
    exact stageValue_neutralPadding_eq (active 0) d child

end LeanPapers.DirectSums.Risk
