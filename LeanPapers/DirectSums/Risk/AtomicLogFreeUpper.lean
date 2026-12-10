import LeanPapers.DirectSums.Risk.AtomicExpectation
import LeanPapers.DirectSums.Risk.FiniteSupportUpper

/-! The log-free upper bound for arbitrary countably supported labeled laws. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*}

def atomicPopulationLoss (p : PMF (X × Y)) (h : X → Y) : ℝ :=
  atomicExpect p (fun z => error (h z.1) z.2)

def atomicExpectedLoss {n : ℕ} (p : PMF (X × Y)) (A : Learner X Y n) : ℝ :=
  atomicIIDExpect p (n+1) (fun s => error (A (Fin.tail s) (s 0).1) (s 0).2)

def atomicAgnosticExcess {n : ℕ} (H : Set (X → Y)) (p : PMF (X × Y)) (A : Learner X Y n) : ℝ :=
  atomicExpectedLoss p A - sInf (atomicPopulationLoss p '' H)

theorem atomicPopulationLoss_truncate_abs (p : PMF (X × Y)) (S : Finset (X × Y))
    (hS : 0 < retainedAtomicMass p S) (h : X → Y) :
    |atomicPopulationLoss p h - (atomicTruncate p S hS).populationLoss h| ≤ 1-retainedAtomicMass p S :=
  atomicExpect_truncate_abs p S hS _ (fun z => ⟨error_nonneg (h z.1) z.2,error_le_one (h z.1) z.2⟩)

theorem atomicExpectedLoss_truncate_abs {n : ℕ} (p : PMF (X × Y)) (S : Finset (X × Y))
    (hS : 0 < retainedAtomicMass p S) (A : Learner X Y n) :
    |atomicExpectedLoss p A - (atomicTruncate p S hS).expectedLoss A| ≤ ((n : ℝ)+1)*(1-retainedAtomicMass p S) := by
  let f (s : Fin (n+1) → X × Y) := error (A (Fin.tail s) (s 0).1) (s 0).2
  have he := atomicIIDExpect_truncate_abs p S hS (n+1) f (fun s => ⟨error_nonneg _ _,error_le_one _ _⟩)
  let q := (atomicTruncate p S hS).law
  have hEval : (Law.pi (fun _ : Fin (n+1) => q)).expect (fun s => f (fun i => (s i).val)) =
      (atomicTruncate p S hS).expectedLoss A := by
    rw [Law.expect_iid_insert q 0]
    unfold FiniteAtomLaw.expectedLoss FiniteAtomLaw.populationLoss
    change (Law.pi (fun _ : Fin n => q)).expect _ = (Law.pi (fun _ : Fin n => q)).expect _
    apply congrArg (Law.pi (fun _ : Fin n => q)).expect
    funext s
    apply congrArg q.expect
    funext z
    have hcons (i : Fin (n+1)) : (@Fin.insertNth n (fun _ => ↥(atomicTruncate p S hS).atoms) 0 z s i).val =
        (@Fin.cons n (fun _ => X × Y) z.val (fun j => (s j).val)) i := by
      rw [Fin.insertNth_zero']
      exact Fin.cases rfl (fun _ => rfl) i
    calc
      _ = f (Fin.cons z.val (fun j => (s j).val)) := congrArg f (funext hcons)
      _ = _ := by simp only [f, Fin.tail_cons, Fin.cons_zero]
  change |atomicIIDExpect p (n+1) f - _| ≤ _
  rw [← hEval]
  simpa only [Nat.cast_succ] using he

/-- The same deterministic learner works for all probability mass functions on
the labeled space, including PMFs with infinite countable support. -/
theorem exists_deterministic_atomic_agnosticUpper [Nonempty Y] {H : Set (X → Y)} (hH : H.Nonempty)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hn : 0 < n) :
    ∃ A : Learner X Y n, ∀ p : PMF (X × Y), atomicAgnosticExcess H p A ≤
      finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  let B := finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ)
  obtain ⟨A, hA⟩ := exists_deterministic_finiteSupport_agnosticUpper hH hd hD hN hv hn
  refine ⟨A, fun p => ?_⟩
  have hgap (h : X → Y) (hh : h ∈ H) : atomicExpectedLoss p A ≤ atomicPopulationLoss p h + B := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η := min (1/2 : ℝ) (ε/((n : ℝ)+2))
    have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
    have hη₁ : η ≤ 1/2 := min_le_left _ _
    have hη₂ : η ≤ ε/((n : ℝ)+2) := min_le_right _ _
    obtain ⟨S,hS⟩ := exists_retainedAtomicMass_gt p hη
    have hS₀ : 0 < retainedAtomicMass p S := by linarith
    let q := atomicTruncate p S hS₀
    have hEx := (abs_le.mp (atomicExpectedLoss_truncate_abs p S hS₀ A)).2
    have hPo := (abs_le.mp (atomicPopulationLoss_truncate_abs p S hS₀ h)).1
    have hF : q.expectedLoss A - sInf (q.populationLoss '' H) ≤ B := hA q
    have hbase : sInf (q.populationLoss '' H) ≤ q.populationLoss h := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨g, _, rfl⟩
        exact q.law.expect_nonneg _ (fun z => error_nonneg _ _)
      · exact ⟨h,hh,rfl⟩
    have hw : 1-retainedAtomicMass p S ≤ ε/((n : ℝ)+2) := (by linarith : 1-retainedAtomicMass p S ≤ η).trans hη₂
    have hε' := (le_div_iff₀ (show 0 < (n : ℝ)+2 by positivity)).mp hw
    change atomicExpectedLoss p A - q.expectedLoss A ≤ ((n : ℝ)+1)*(1-retainedAtomicMass p S) at hEx
    change -(1-retainedAtomicMass p S) ≤ atomicPopulationLoss p h - q.populationLoss h at hPo
    nlinarith only [hEx, hPo, hF, hbase, hε']
  have hi : atomicExpectedLoss p A - B ≤ sInf (atomicPopulationLoss p '' H) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨h,hh,rfl⟩
    exact sub_le_iff_le_add.mpr (hgap h hh)
  unfold atomicAgnosticExcess
  linarith only [hi]

/-- On countable discrete measurable spaces the atomic-law learner is jointly measurable. -/
theorem exists_measurable_countable_agnosticUpper [Countable X] [Countable Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} (hH : H.Nonempty) {d v n : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hn : 0 < n) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ p : PMF (X × Y), atomicAgnosticExcess H p A ≤
        finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨A,hA⟩ := exists_deterministic_atomic_agnosticUpper hH hd hD hN hv hn
  exact ⟨A, measurable_of_countable _, hA⟩

end LeanPapers.DirectSums.Risk
