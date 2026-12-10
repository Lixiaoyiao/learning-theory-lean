import LeanPapers.DirectSums.Risk.MenuSchedule
import LeanPapers.DirectSums.Risk.SequentialGame

/-! Extract causal prediction from the ordered, menu-restricted game. -/

open scoped BigOperators Classical
open Set

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The positive-mass labels at an input are the ordinary actions of the game. -/
abbrev MenuSupport (w : X → Law Y) (x : X) := {y : Y // 0 < (w x).mass y}

private def menuOutcome (w : X → Law Y) (x : X) (y : Y) : Option (MenuSupport w x) :=
  if h : 0 < (w x).mass y then some ⟨y, h⟩ else none

/-- The finite game with position-dependent ordinary alphabets and a neutral outcome. -/
def poolGame (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (Fin m → X) → ((Fin m → Option Y) → ℝ) → SequentialGame
  | 0, _, V => .terminal (V Fin.elim0)
  | _ + 1, xs, V =>
    letI : Nonempty (MenuSupport w (xs 0)) := ⟨⟨default, hdefault (xs 0)⟩⟩
    .stage (MenuSupport w (xs 0)) fun a =>
      poolGame w default hdefault (Fin.tail xs) (fun rest => V (Fin.cons (a.map Subtype.val) rest))

private def poolPath (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (xs : Fin m → X) → (V : (Fin m → Option Y) → ℝ) →
    (Fin m → Y) → (poolGame w default hdefault xs V).Path
  | 0, _, _, _ => PUnit.unit
  | _ + 1, xs, V, ys =>
    let a := menuOutcome w (xs 0) (ys 0)
    ⟨a, poolPath w default hdefault (Fin.tail xs) (fun t => V (Fin.cons (a.map Subtype.val) t)) (Fin.tail ys)⟩

private def poolPrediction (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (xs : Fin m → X) → (V : (Fin m → Option Y) → ℝ) →
    (poolGame w default hdefault xs V).Strategy → (Fin m → Y) → Fin m → Law Y
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, xs, V, P, ys =>
    let a := menuOutcome w (xs 0) (ys 0)
    Fin.cons (P.1.map Subtype.val)
      (poolPrediction w default hdefault (Fin.tail xs) (fun t => V (Fin.cons (a.map Subtype.val) t)) (P.2 a) (Fin.tail ys))

omit [Fintype X] in
private theorem poolPrediction_causal (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (P : (poolGame w default hdefault xs V).Strategy)
    (ys ys' : Fin m → Y) (i : Fin m) (hy : ∀ j < i, ys j = ys' j) :
    poolPrediction w default hdefault xs V P ys i = poolPrediction w default hdefault xs V P ys' i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    revert hy
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _
      simp only [poolPrediction, Fin.cons_zero]
    · intro hy
      have h0 : ys 0 = ys' 0 := hy 0 (Fin.succ_pos j)
      simp only [poolPrediction, Fin.cons_succ]
      rw [h0]
      apply ih
      intro k hk
      exact hy k.succ (Fin.succ_lt_succ_iff.mpr hk)

omit [Fintype X] in
private theorem stageCharge_menuOutcome (w : X → Law Y) (x : X) (y : Y)
    (P : Law (MenuSupport w x)) : stageCharge P (menuOutcome w x y) = (P.map Subtype.val).mass y := by
  by_cases hy : 0 < (w x).mass y
  · have heq (a : MenuSupport w x) : a.val = y ↔ a = ⟨y, hy⟩ := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [stageCharge, menuOutcome, hy, Law.map, heq]
  · have hne (a : MenuSupport w x) : a.val ≠ y := fun hh => hy (hh ▸ a.2)
    simp [stageCharge, menuOutcome, hy, Law.map, hne]

omit [Fintype X] in
private theorem poolGame_regret_eq (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (P : (poolGame w default hdefault xs V).Strategy)
    (ys : Fin m → Y) :
    (poolGame w default hdefault xs V).regret P (poolPath w default hdefault xs V ys) =
      V (fun i => (menuOutcome w (xs i) (ys i)).map Subtype.val) -
        ∑ i, (poolPrediction w default hdefault xs V P ys i).mass (ys i) := by
  induction m with
  | zero =>
    simp [poolGame, poolPath, SequentialGame.regret]
    exact congrArg V (funext fun i => i.elim0)
  | succ m ih =>
    let a := menuOutcome w (xs 0) (ys 0)
    let W (rest : Fin m → Option Y) := V (Fin.cons (a.map Subtype.val) rest)
    have ht : Fin.cons (a.map Subtype.val) (fun i : Fin m => (menuOutcome w (xs i.succ) (ys i.succ)).map Subtype.val) =
        fun i : Fin (m + 1) => (menuOutcome w (xs i) (ys i)).map Subtype.val := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [a]
    change (poolGame w default hdefault (Fin.tail xs) W).regret (P.2 a)
      (poolPath w default hdefault (Fin.tail xs) W (Fin.tail ys)) - stageCharge P.1 a = _
    rw [ih, stageCharge_menuOutcome, Fin.sum_univ_succ]
    simp only [W, Fin.tail_def, ht, poolPrediction, Fin.cons_zero, Fin.cons_succ]
    ring

/-- Terminal score of the paper's penalized comparator on the erased label path. -/
def poolComparatorValue {m : ℕ} (w : X → Law Y) (γ : ℝ) (H : Set (X → Y))
    (xs : Fin m → X) (labels : Fin m → Option Y) : ℝ :=
  sSup ((fun h : X → Y => ∑ i, (labels i).elim 0 (fun y => penalizedHit w γ h (xs i, y))) '' H)

private theorem penalizedHit_le_poolComparatorValue {m : ℕ} (w : X → Law Y) (γ : ℝ)
    {H : Set (X → Y)} (xs : Fin m → X) (ys : Fin m → Y) (h : X → Y) (hh : h ∈ H) :
    (∑ i, penalizedHit w γ h (xs i, ys i)) ≤ poolComparatorValue w γ H xs
      (fun i => (menuOutcome w (xs i) (ys i)).map Subtype.val) := by
  unfold poolComparatorValue
  apply le_csSup ((Set.toFinite _).bddAbove)
  refine ⟨h, hh, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < (w (xs i)).mass (ys i)
  · simp [menuOutcome, hp]
  · simp [menuOutcome, hp, penalizedHit]

/-- Backward induction on the exact menu-restricted game provides a causal forward rule
with pathwise regret bounded by any uniform bound on the game value. -/
theorem exists_forwardRule_of_poolGame_value_le {m : ℕ} (w : X → Law Y) (default : Y)
    (hdefault : ∀ x, 0 < (w x).mass default) (γ ρ : ℝ) (H : Set (X → Y))
    (hvalue : ∀ xs : Fin m → X, (poolGame w default hdefault xs (poolComparatorValue w γ H xs)).value ≤ ρ) :
    ∃ F : ForwardRule X Y m, ∀ (h : X → Y), h ∈ H → ∀ s : LabeledSample X Y m,
      (∑ i, penalizedHit w γ h (s i)) - (∑ i, (F.predict s i).mass (s i).2) ≤ ρ := by
  choose P hP using (fun xs : Fin m → X => (poolGame w default hdefault xs (poolComparatorValue w γ H xs)).exists_optimal_strategy)
  let pred (xs : Fin m → X) := poolPrediction w default hdefault xs (poolComparatorValue w γ H xs) (P xs)
  refine ⟨⟨fun s => pred (Prod.fst ∘ s) (Prod.snd ∘ s), ?_⟩, fun h hh s => ?_⟩
  · intro s t i hx hy
    change pred (Prod.fst ∘ s) (Prod.snd ∘ s) i = pred (Prod.fst ∘ t) (Prod.snd ∘ t) i
    rw [show Prod.fst ∘ s = Prod.fst ∘ t from funext hx]
    exact poolPrediction_causal w default hdefault _ _ _ _ _ i hy
  · let xs := Prod.fst ∘ s
    let ys := Prod.snd ∘ s
    let V := poolComparatorValue w γ H xs
    have hbound := (hP xs (poolPath w default hdefault xs V ys)).trans (hvalue xs)
    rw [poolGame_regret_eq] at hbound
    have hc := penalizedHit_le_poolComparatorValue w γ xs ys h hh
    exact (sub_le_sub_right hc _).trans hbound

/-- End-to-end finite statistical reduction with the concrete menu sampler, ordered game,
random test insertion and iid reserve. The remaining analytic premise bounds the value of
the specified finite games. -/
theorem exists_deterministic_scheduledMenu_of_gameValue_le {H : Set (X → Y)} [Nonempty Y]
    (hH : H.Nonempty) {d n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (J reserve : ℕ)
    (default : Y) {γ ρ : ℝ} (hγ : 0 ≤ γ)
    (hvalue : ∀ (L : StageMenuHistory X Y J) (xs : Fin (n + 1) → X),
      (poolGame (weightedStageMenu default L.val) default
        (fun x => lt_of_lt_of_le (by norm_num) (half_le_weightedStageMenu_default default L.val x)) xs
        (poolComparatorValue (weightedStageMenu default L.val) γ H xs)).value ≤ ρ) :
    ∃ B : Learner X Y ((reserve + 1) + (menuScheduleSize d J + n)), ∀ p : Law (X × Y),
      agnosticExcess H p B ≤ ρ / ((n : ℝ) + 1) + 5 * (1 / 2 : ℝ) ^ J +
        γ * ((1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
          5 * (1 / 4 / 64 : ℝ) ^ (-(1 / 8 : ℝ)) / (1 - ((1 / 8 : ℝ) ^ (-(1 / 8 : ℝ)) * (1 / 2)))) +
        2 / ((reserve : ℝ) + 1) := by
  choose F hF using (fun L : StageMenuHistory X Y J =>
    exists_forwardRule_of_poolGame_value_le (weightedStageMenu default L.val) default
      (fun x => lt_of_lt_of_le (by norm_num) (half_le_weightedStageMenu_default default L.val x)) γ ρ H (hvalue L))
  exact exists_deterministic_scheduledMenu_le hH hd hD J reserve default F hγ hF

end LeanPapers.DirectSums.Risk
