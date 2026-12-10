import A4CHNamedBayesProduct

/-! Canonical iid equality-pattern recoding does not merge any two
realizable tuples of coordinate patterns. -/

open scoped Classical

noncomputable section

namespace A4CH

variable {Θ : Type}

private theorem iidBits_recover (r : ℕ) (A : Fin r → Θ → Θ → Bool)
    (hA : ∀ i θ, A i θ θ = true) (i : Fin r) (θ θ' : Θ) :
    (decide (∀ k, A k θ (if k = i then θ' else θ) = true)) = A i θ θ' := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨fun h => ?_,fun h k => ?_⟩
  · simpa only [if_pos rfl] using h i
  · by_cases hk : k = i
    · subst k
      rw [if_pos rfl]
      exact h
    · rw [if_neg hk]
      exact hA k θ

/-- Canonical coordinate recoding is injective on equality patterns whose
self-comparisons are true. In particular it is injective on every tuple
of realized coordinate equality patterns. -/
theorem iidBayesPattern_injOn_valid (r : ℕ) :
    Set.InjOn (iidBayesPattern (Θ := Θ) r)
      {p : Fin r → BayesPattern Θ | ∀ i, (p i).Valid} := by
  intro p hp q hq he
  have hp' : ∀ i, (p i).Valid := hp
  have hq' : ∀ i, (q i).Valid := hq
  funext i
  apply Prod.ext
  · funext θ θ'
    let a : Fin r → Θ := fun _ => θ
    let b : Fin r → Θ := fun k => if k = i then θ' else θ
    have hh := congrArg (fun P : BayesPattern (Fin r → Θ) => P.1 a b) he
    exact (iidBits_recover r (fun k => (p k).1) (fun k y => ((hp' k).1 y y).mpr rfl) i θ θ').symm.trans
      (hh.trans (iidBits_recover r (fun k => (q k).1) (fun k y => ((hq' k).1 y y).mpr rfl) i θ θ'))
  · funext θ θ'
    let a : Fin r → Θ := fun _ => θ
    let b : Fin r → Θ := fun k => if k = i then θ' else θ
    have hh := congrArg (fun P : BayesPattern (Fin r → Θ) => P.2 a b) he
    exact (iidBits_recover r (fun k => (p k).2) (fun k y => ((hp' k).2 y y).mpr rfl) i θ θ').symm.trans
      (hh.trans (iidBits_recover r (fun k => (q k).2) (fun k y => ((hq' k).2 y y).mpr rfl) i θ θ'))

#print axioms iidBayesPattern_injOn_valid

end A4CH
