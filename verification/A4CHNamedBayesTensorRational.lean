import A4CHNamedBayesTensor

/-! The exact rational Bayes coefficient after iid equality recoding. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open scoped Classical BigOperators

noncomputable section

namespace A4CH

variable {Θ : Type} [Fintype Θ]

private theorem pointBayes_fintype {T : Type} [Nonempty T] (f g : Fintype T)
    (a y : Θ → T) (π : Law Θ) :
    @bayesAccuracy Θ T T _ f f _ (@pointExperiment Θ T T f f a y) π =
      @bayesAccuracy Θ T T _ g g _ (@pointExperiment Θ T T g g a y) π :=
  congrArg (fun u : Fintype T => @bayesAccuracy Θ T T _ u u _ (@pointExperiment Θ T T u u a y) π)
    (Subsingleton.elim f g)

set_option maxHeartbeats 750000 in
theorem bayesPatternWeight_iid (r : ℕ) (π : RationalPrior Θ) (p : Fin r → BayesPattern Θ)
    (h : ∀ i, (p i).Valid) :
    bayesPatternWeight (π.iid r) (iidBayesPattern r p) = ∏ i, bayesPatternWeight π (p i) := by
  apply (Rat.cast_injective (α := ℝ))
  rw [Rat.cast_prod]
  simp only [bayesPatternWeight_cast, RationalPrior.iid_law]
  let f : Fintype ((Fin r → Θ) → Bool) := @Pi.instFintype (Fin r → Θ) (fun _ => Bool)
    bSet.decidable_eq_𝔹 inferInstance (fun _ => Bool.fintype)
  let g : Fintype ((Fin r → Θ) → Bool) := @Pi.instFintype (Fin r → Θ) (fun _ => Bool)
    (@Fintype.decidablePiFintype (Fin r) (fun _ => Θ) (fun _ => bSet.decidable_eq_𝔹) (Fin.fintype r))
    inferInstance (fun _ => Bool.fintype)
  exact (pointBayes_fintype f g (iidBayesPattern r p).1 (iidBayesPattern r p).2
    (Law.pi (fun _ : Fin r => π.law))).trans (bayesAccuracy_iidPatterns r π.law p h)

#print axioms bayesPatternWeight_iid

end A4CH
