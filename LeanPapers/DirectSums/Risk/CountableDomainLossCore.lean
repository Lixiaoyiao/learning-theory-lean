import LeanPapers.DirectSums.Risk.PointwiseGraphDeviation

/-! Countable discrete inputs and labels give a countable core by finite trace selection. -/

namespace LeanPapers.DirectSums.Risk

open Set Filter
open scoped Classical
noncomputable section

private theorem hasCountableLossCore_of_class_countable {X Y : Type*} {H : Set (X → Y)} (hH : H.Countable) :
    HasCountableLossCore H := by
  refine ⟨H, subset_rfl, hH, ?_⟩
  intro f hf
  exact ⟨fun _ => ⟨f,hf⟩,fun _ => Filter.Eventually.of_forall (fun _ => rfl)⟩

/-- Every class with countable inputs and labels has representatives matching each
realized finite prefix, whether or not the class itself is countable. -/
theorem hasCountableLossCore_of_countable {X Y : Type*} [Countable X] [Countable Y]
    (H : Set (X → Y)) : HasCountableLossCore H := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    letI := hX
    exact hasCountableLossCore_of_class_countable (Set.to_countable H)
  | inr hX =>
    letI := hX
    obtain ⟨e,he⟩ := exists_surjective_nat X
    let Trace (n : ℕ) := {r : Fin (n+1) → Y // ∃ f ∈ H, ∀ i : Fin (n+1), f (e i) = r i}
    let representative (s : Σ n, Trace n) : X → Y := Classical.choose s.2.property
    have hRep (s : Σ n, Trace n) : representative s ∈ H ∧
        ∀ i : Fin (s.1+1), representative s (e i) = s.2.val i := Classical.choose_spec s.2.property
    let G := Set.range representative
    have hG : G ⊆ H := by
      rintro _ ⟨s,rfl⟩
      exact (hRep s).1
    have hCountTrace (n : ℕ) : Countable (Trace n) := by
      dsimp [Trace]
      infer_instance
    letI : ∀ n, Countable (Trace n) := hCountTrace
    refine ⟨G,hG,Set.countable_range representative,?_⟩
    intro f hf
    let row (n : ℕ) : Trace n := ⟨fun i => f (e i),f,hf,fun _ => rfl⟩
    let s (n : ℕ) : G := ⟨representative ⟨n,row n⟩,⟨⟨n,row n⟩,rfl⟩⟩
    refine ⟨s,fun z => ?_⟩
    obtain ⟨i,hi⟩ := he z.1
    filter_upwards [eventually_ge_atTop i] with n hn
    have hj : i < n+1 := Nat.lt_succ_of_le hn
    have heq : (s n).val z.1 = f z.1 := by
      rw [← hi]
      exact (hRep ⟨n,row n⟩).2 ⟨i,hj⟩
    unfold booleanLoss
    rw [heq]

end
end LeanPapers.DirectSums.Risk
