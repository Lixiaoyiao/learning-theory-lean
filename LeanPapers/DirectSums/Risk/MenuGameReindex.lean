import LeanPapers.DirectSums.Risk.MaskedForwardGame
import LeanPapers.DirectSums.Risk.PoolPathStatistics

/-! Active slot names can be replaced by their actual menu labels without
changing the finite game's value. -/

open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem stageValue_map_equiv_le {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (e : A ≃ B) (u : Option B → ℝ) :
    stageValue (fun a => u (a.map e)) ≤ stageValue u := by
  obtain ⟨p,hP⟩ := stageValue_achieved u
  obtain ⟨a,ha⟩ := stageValue_le_any_rule (fun a => u (a.map e)) (p.map e.symm)
  apply ha.trans
  cases a with
  | none => exact hP none
  | some b =>
    have h := Law.mass_map_inj p e.symm e.symm.injective (e b)
    rw [e.symm_apply_apply] at h
    simpa only [Option.map_some,stageCharge,Option.elim_some,h] using hP (some (e b))

theorem stageValue_map_equiv {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (u : Option B → ℝ) : stageValue (fun a => u (a.map e)) = stageValue u := by
  refine le_antisymm (stageValue_map_equiv_le e u) ?_
  have he : (fun b : Option B => u ((b.map e.symm).map e)) = u := by
    funext b
    cases b <;> simp
  have h := stageValue_map_equiv_le e.symm (fun a => u (a.map e))
  rw [he] at h
  exact h

/-- An active-slot encoding is exactly the original finite pool game when
each slot is bijectively identified with one positive-mass menu label. -/
theorem activeAlphabetGame_value_eq_poolGame {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (w : X → Law Y) (default : Y) (hDefault : ∀ x, 0 < (w x).mass default)
    (m : ℕ) (xs : Fin m → X) (active : Fin m → A → Bool)
    (hActive : ∀ i, ∃ a, active i a = true) (decode : Fin m → A → Y)
    (e : ∀ i, {a // active i a = true} ≃ MenuSupport w (xs i))
    (he : ∀ i a, (e i a).val = decode i a.val)
    (V : (Fin m → Option Y) → ℝ) :
    (activeAlphabetGame A m active hActive (fun ys => V (fun i => (ys i).map (decode i)))).value =
      (poolGame w default hDefault xs V).value := by
  induction m with
  | zero =>
    simp only [activeAlphabetGame,poolGame,SequentialGame.value]
    exact congrArg V (funext (fun i => i.elim0))
  | succ m ih =>
    let U (b : Option (MenuSupport w (xs 0))) (ys : Fin m → Option Y) :=
      V (Fin.cons (b.map Subtype.val) ys)
    let child (b : Option (MenuSupport w (xs 0))) :=
      (poolGame w default hDefault (Fin.tail xs) (U b)).value
    letI : Nonempty {a // active 0 a = true} := ⟨⟨Classical.choose (hActive 0),Classical.choose_spec (hActive 0)⟩⟩
    letI : Nonempty (MenuSupport w (xs 0)) := ⟨⟨default,hDefault _⟩⟩
    have hHead (a : Option {a // active 0 a = true}) :
        (a.map Subtype.val).map (decode 0) = (a.map (e 0)).map Subtype.val := by
      cases a with
      | none => rfl
      | some a => simpa only [Option.map_some,Option.some.injEq] using (he 0 a).symm
    have hPath (a : Option {a // active 0 a = true}) (ys : Fin m → Option A) :
        (fun i => Option.map (decode i)
          (Fin.cons (α := fun _ : Fin (m+1) => Option A) (a.map Subtype.val) ys i)) =
          Fin.cons ((a.map (e 0)).map Subtype.val) (fun i : Fin m => (ys i).map (decode i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hHead a
      · simp only [Fin.cons_succ]
    have hChild (a : Option {a // active 0 a = true}) :
        (activeAlphabetGame A m (Fin.tail active) (fun i => hActive i.succ)
          (fun ys => V (fun i => Option.map (decode i)
            (Fin.cons (α := fun _ : Fin (m+1) => Option A) (a.map Subtype.val) ys i)))).value =
            child (a.map (e 0)) := by
      simp_rw [hPath]
      exact ih (Fin.tail xs) (Fin.tail active) (fun i => hActive i.succ) (Fin.tail decode)
        (fun i => e i.succ) (fun i => he i.succ) (U (a.map (e 0)))
    change stageValue (fun a : Option {a // active 0 a = true} =>
      (activeAlphabetGame A m (Fin.tail active) (fun i => hActive i.succ)
        (fun ys => V (fun i => Option.map (decode i)
          (Fin.cons (α := fun _ : Fin (m+1) => Option A) (a.map Subtype.val) ys i)))).value) =
      stageValue child
    rw [funext hChild]
    exact stageValue_map_equiv (e 0) child

end LeanPapers.DirectSums.Risk
