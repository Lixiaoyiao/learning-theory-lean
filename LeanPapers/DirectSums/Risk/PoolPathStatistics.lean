import LeanPapers.DirectSums.Risk.CenteredStoppedTrace
import LeanPapers.DirectSums.Risk.ForwardGame
import LeanPapers.DirectSums.Risk.GameConcentration

/-! Coordinate statistics of the actual ordered, menu-restricted prediction game. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

theorem mass_map_inj (p : Law A) (f : A → B) (hf : Function.Injective f) (a : A) :
    (p.map f).mass (f a) = p.mass a := by
  simp [Law.map, hf.eq_iff]

theorem mass_map_outside (p : Law A) (f : A → B) (b : B) (hb : ∀ a, f a ≠ b) :
    (p.map f).mass b = 0 := by
  simp [Law.map, hb]

end Law

private theorem optionMap_injective {A B : Type*} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [hf.eq_iff]

private theorem maxLabelMass_upper {A : Type*} [Fintype A] [Nonempty A] (q : Law (Option A)) (c : ℝ)
    (h : ∀ a, q.mass (some a) ≤ c) : maxLabelMass q ≤ c := by
  unfold maxLabelMass
  apply Finset.max'_le
  intro a ha
  change a ∈ Finset.univ.image (fun x : A => q.mass (some x)) at ha
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  exact h x

private theorem maxLabelMass_map {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (q : Law (Option A)) (f : A → B) (hf : Function.Injective f) :
    maxLabelMass (q.map (Option.map f)) = maxLabelMass q := by
  apply le_antisymm
  · apply maxLabelMass_upper
    intro b
    by_cases h : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := h
      simpa only [← Option.map_some, Law.mass_map_inj q _ (optionMap_injective hf)] using mass_le_maxLabelMass q a
    · rw [Law.mass_map_outside]
      · let a := Classical.choice ‹Nonempty A›
        exact (q.mass_nonneg (some a)).trans (mass_le_maxLabelMass q a)
      · intro a
        cases a with
        | none => simp
        | some a => exact fun ha => h ⟨a, Option.some.inj ha⟩
  · apply maxLabelMass_upper
    intro a
    have he := Law.mass_map_inj q (Option.map f) (optionMap_injective hf) (some a)
    exact he.ge.trans (mass_le_maxLabelMass (q.map (Option.map f)) (f a))

private theorem centeredIncrement_map {A B : Type*} [Fintype A] [Fintype B]
    (q : Law (Option A)) (f : A → B) (δ : B → ℝ) (a : Option A) :
    centeredIncrement (q.map (Option.map f)) δ (a.map f) = centeredIncrement q (δ ∘ f) a := by
  unfold centeredIncrement
  rw [Law.expect_map]
  congr 1
  · cases a <;> rfl
  · apply congrArg q.expect
    funext b
    cases b <;> rfl

variable {X Y : Type*} [Fintype Y]

/-- Read the labels of a game path in the common label alphabet. -/
def poolGameLabels (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (xs : Fin m → X) → (V : (Fin m → Option Y) → ℝ) →
      (poolGame w default hdefault xs V).Path → Fin m → Option Y
  | 0, _, _, _ => Fin.elim0
  | _+1, xs, V, a =>
    let la := a.1.map Subtype.val
    Fin.cons la (poolGameLabels w default hdefault (Fin.tail xs) (fun rest => V (Fin.cons la rest)) a.2)

/-- Read each node's adversary prior in the common alphabet. -/
def poolGamePriors (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (xs : Fin m → X) → (V : (Fin m → Option Y) → ℝ) →
      (poolGame w default hdefault xs V).Adversary → (poolGame w default hdefault xs V).Path →
      Fin m → Law (Option Y)
  | 0, _, _, _, _ => Fin.elim0
  | _+1, xs, V, q, a =>
    let la := a.1.map Subtype.val
    Fin.cons (q.1.map (Option.map Subtype.val))
      (poolGamePriors w default hdefault (Fin.tail xs) (fun rest => V (Fin.cons la rest)) (q.2 a.1) a.2)

/-- Restrict a deterministic full-alphabet vector to each stage's menu support. -/
def poolGameIncrement (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) :
    {m : ℕ} → (xs : Fin m → X) → (V : (Fin m → Option Y) → ℝ) →
      (Fin m → Y → ℝ) → (poolGame w default hdefault xs V).IncrementTree
  | 0, _, _, _ => PUnit.unit
  | _+1, xs, V, δ =>
    (fun y => δ 0 y.val, fun a => poolGameIncrement w default hdefault (Fin.tail xs)
      (fun rest => V (Fin.cons (a.map Subtype.val) rest)) (Fin.tail δ))

theorem poolGame_terminalScore_eq (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (a : (poolGame w default hdefault xs V).Path) :
    (poolGame w default hdefault xs V).terminalScore a = V (poolGameLabels w default hdefault xs V a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (poolGame w default hdefault (Fin.tail xs) (fun rest => V (Fin.cons (a.1.map Subtype.val) rest))).terminalScore a.2 = _
    rw [ih]
    rfl

theorem poolGame_label_supported (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (a : (poolGame w default hdefault xs V).Path)
    (i : Fin m) (y : Y) (h : poolGameLabels w default hdefault xs V a i = some y) : 0 < (w (xs i)).mass y := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · intro h
      change a.1.map Subtype.val = some y at h
      cases ha : a.1 with
      | none => simp [ha] at h
      | some z =>
        have hz : z.val = y := by simpa only [ha, Option.map_some, Option.some.injEq] using h
        exact hz ▸ z.property
    · exact ih (Fin.tail xs) _ a.2 i

theorem poolGame_increment_bounded (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (δ : Fin m → Y → ℝ)
    (hδ : ∀ i y, |δ i y| ≤ 1) :
    (poolGame w default hdefault xs V).incrementsBounded (poolGameIncrement w default hdefault xs V δ) := by
  induction m with
  | zero => exact trivial
  | succ m ih => exact ⟨fun y => hδ 0 y.val, fun a => ih (Fin.tail xs) _ (Fin.tail δ) (fun i => hδ i.succ)⟩

theorem poolGame_incrementScore_eq (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ) (q : (poolGame w default hdefault xs V).Adversary)
    (a : (poolGame w default hdefault xs V).Path) (δ : Fin m → Y → ℝ) :
    (poolGame w default hdefault xs V).incrementScore q (poolGameIncrement w default hdefault xs V δ) a =
      ∑ i, centeredIncrement (poolGamePriors w default hdefault xs V q a i) (δ i) (poolGameLabels w default hdefault xs V a i) := by
  induction m with
  | zero => simp [poolGame, SequentialGame.incrementScore]
  | succ m ih =>
    let la := a.1.map Subtype.val
    let V' (rest : Fin m → Option Y) := V (Fin.cons la rest)
    change centeredIncrement q.1 (fun y => δ 0 y.val) a.1 +
      (poolGame w default hdefault (Fin.tail xs) V').incrementScore (q.2 a.1)
        (poolGameIncrement w default hdefault (Fin.tail xs) V' (Fin.tail δ)) a.2 = _
    rw [Fin.sum_univ_succ, ih]
    simp only [poolGamePriors, poolGameLabels, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
    exact congrArg (fun s => s + _) (centeredIncrement_map q.1 Subtype.val (δ 0) a.1).symm

theorem poolGame_pathBaseline_eq [Nonempty Y] (w : X → Law Y) (default : Y)
    (hdefault : ∀ x, 0 < (w x).mass default) {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ)
    (q : (poolGame w default hdefault xs V).Adversary) (a : (poolGame w default hdefault xs V).Path) :
    (poolGame w default hdefault xs V).pathBaseline q a =
      ∑ i, maxLabelMass (poolGamePriors w default hdefault xs V q a i) := by
  induction m with
  | zero => simp [poolGame, SequentialGame.pathBaseline]
  | succ m ih =>
    letI : Nonempty (MenuSupport w (xs 0)) := ⟨⟨default, hdefault (xs 0)⟩⟩
    let V' (rest : Fin m → Option Y) := V (Fin.cons (a.1.map Subtype.val) rest)
    change maxLabelMass q.1 + (poolGame w default hdefault (Fin.tail xs) V').pathBaseline (q.2 a.1) a.2 = _
    rw [Fin.sum_univ_succ, ih]
    simp only [poolGamePriors, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
    exact congrArg (fun s => s + _) (maxLabelMass_map q.1 Subtype.val Subtype.val_injective).symm

theorem poolGame_incrementVariance_le [Nonempty Y] (w : X → Law Y) (default : Y)
    (hdefault : ∀ x, 0 < (w x).mass default) {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ)
    (q : (poolGame w default hdefault xs V).Adversary) (a : (poolGame w default hdefault xs V).Path)
    (δ : Fin m → Y → ℝ) :
    (poolGame w default hdefault xs V).incrementVariance q (poolGameIncrement w default hdefault xs V δ) a ≤
      ∑ i, maxLabelMass (poolGamePriors w default hdefault xs V q a i) * (∑ y, δ i y ^ 2) := by
  induction m with
  | zero => simp [poolGame, SequentialGame.incrementVariance]
  | succ m ih =>
    let A := MenuSupport w (xs 0)
    letI : Nonempty A := ⟨⟨default, hdefault (xs 0)⟩⟩
    let V' (rest : Fin m → Option Y) := V (Fin.cons (a.1.map Subtype.val) rest)
    change maxLabelMass q.1 * (∑ y : A, δ 0 y.val ^ 2) +
      (poolGame w default hdefault (Fin.tail xs) V').incrementVariance (q.2 a.1)
        (poolGameIncrement w default hdefault (Fin.tail xs) V' (Fin.tail δ)) a.2 ≤ _
    rw [Fin.sum_univ_succ]
    simp only [poolGamePriors, Fin.cons_zero, Fin.cons_succ]
    refine add_le_add ?_ (ih (Fin.tail xs) V' (q.2 a.1) a.2 (Fin.tail δ))
    rw [maxLabelMass_map q.1 Subtype.val Subtype.val_injective]
    apply mul_le_mul_of_nonneg_left _ ((q.1.mass_nonneg (some ⟨default, hdefault (xs 0)⟩)).trans (mass_le_maxLabelMass _ _))
    calc
      _ = ∑ y ∈ (Finset.univ : Finset A).image Subtype.val, δ 0 y ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => sq_nonneg _)

theorem poolGame_prior_label_pos (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ)
    (q : (poolGame w default hdefault xs V).Adversary) (a : (poolGame w default hdefault xs V).Path)
    (hpos : 0 < ((poolGame w default hdefault xs V).pathLaw q).mass a) (i : Fin m) :
    0 < (poolGamePriors w default hdefault xs V q a i).mass (poolGameLabels w default hdefault xs V a i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    let V' (rest : Fin m → Option Y) := V (Fin.cons (a.1.map Subtype.val) rest)
    let p' := (poolGame w default hdefault (Fin.tail xs) V').pathLaw (q.2 a.1)
    change 0 < q.1.mass a.1 * p'.mass a.2 at hpos
    refine Fin.cases ?_ (fun i => ?_) i
    · change 0 < (q.1.map (Option.map Subtype.val)).mass (a.1.map Subtype.val)
      rw [Law.mass_map_inj q.1 _ (optionMap_injective Subtype.val_injective)]
      exact pos_of_mul_pos_left hpos (p'.mass_nonneg _)
    · exact ih (Fin.tail xs) V' (q.2 a.1) a.2 (pos_of_mul_pos_right hpos (q.1.mass_nonneg _)) i

private def uniformFiniteLaw (A : Type*) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hA]

/-- A fixed prediction uniform on the ordinary labels of one pool position. -/
def poolUniform (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) (x : X) : Law Y :=
  letI : Nonempty (MenuSupport w x) := ⟨⟨default, hdefault x⟩⟩
  (uniformFiniteLaw (MenuSupport w x)).map Subtype.val

private theorem poolUniform_stage_charge (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    (x : X) (a : Option (MenuSupport w x)) :
    stageCharge (poolUniform w default hdefault x) (a.map Subtype.val) =
      a.elim 0 (fun _ => (Fintype.card (MenuSupport w x) : ℝ)⁻¹) := by
  cases a with
  | none => rfl
  | some a =>
    letI : Nonempty (MenuSupport w x) := ⟨⟨default, hdefault x⟩⟩
    exact Law.mass_map_inj (uniformFiniteLaw (MenuSupport w x)) Subtype.val Subtype.val_injective a

private theorem poolUniform_centered_stage (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    (x : X) (q : Law (Option (MenuSupport w x))) (a : Option (MenuSupport w x)) (ha : 0 < q.mass a)
    (h : q = Law.point none ∨ ∃ (S : Finset (MenuSupport w x)) (hS : S.Nonempty), q = uniformSubsetPrior S hS) :
    centeredStageScore (q.map (Option.map Subtype.val)) (poolUniform w default hdefault x) (a.map Subtype.val) = 0 := by
  let c := (Fintype.card (MenuSupport w x) : ℝ)⁻¹
  unfold centeredStageScore
  rw [Law.expect_map, poolUniform_stage_charge]
  have he : stageCharge (poolUniform w default hdefault x) ∘ Option.map Subtype.val = fun b => b.elim 0 (fun _ => c) :=
    funext (poolUniform_stage_charge w default hdefault x)
  rw [he]
  rcases h with h | ⟨S,hS,h⟩
  · have hnone : a = none := by
      by_contra hn
      simp [h, Law.point, hn] at ha
    rw [hnone, h, Law.expect_point, sub_self]
  · have hnone : q.mass none = 0 := by rw [h]; rfl
    have hsum := q.sum_mass
    rw [Fintype.sum_option, hnone, zero_add] at hsum
    cases a with
    | none => exact (lt_irrefl 0 (ha.trans_eq hnone)).elim
    | some a =>
      rw [Law.expect, Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, mul_zero, zero_add, ← Finset.sum_mul, hsum, one_mul]
      exact sub_self c

/-- The simple adversary's uniform-menu baseline has no centered charge on its path support. -/
theorem poolGame_uniform_centered_zero (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default)
    {m : ℕ} (xs : Fin m → X) (V : (Fin m → Option Y) → ℝ)
    (q : (poolGame w default hdefault xs V).Adversary) (hq : (poolGame w default hdefault xs V).simple q)
    (a : (poolGame w default hdefault xs V).Path)
    (hpos : 0 < ((poolGame w default hdefault xs V).pathLaw q).mass a) (i : Fin m) :
    centeredStageScore (poolGamePriors w default hdefault xs V q a i) (poolUniform w default hdefault (xs i))
      (poolGameLabels w default hdefault xs V a i) = 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    let V' (rest : Fin m → Option Y) := V (Fin.cons (a.1.map Subtype.val) rest)
    let p' := (poolGame w default hdefault (Fin.tail xs) V').pathLaw (q.2 a.1)
    change 0 < q.1.mass a.1 * p'.mass a.2 at hpos
    refine Fin.cases ?_ (fun i => ?_) i
    · exact poolUniform_centered_stage w default hdefault (xs 0) q.1 a.1 (pos_of_mul_pos_left hpos (p'.mass_nonneg _)) hq.1
    · exact ih (Fin.tail xs) V' (q.2 a.1) (hq.2 a.1) a.2 (pos_of_mul_pos_right hpos (q.1.mass_nonneg _)) i

end LeanPapers.DirectSums.Risk
