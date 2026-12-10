import LeanPapers.DirectSums.Risk.ModePermutationPrior

/-! Exact minimax lower bound for constant concepts from permuted atomic laws. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def constantConcepts (X Y : Type*) : Set (X → Y) := Set.range (fun y : Y => fun _ : X => y)

def finiteLabelBestMass {Y : Type*} [Fintype Y] (p : Law Y) : ℝ := sSup (Set.range p.mass)

def finiteModalRegret {Y : Type*} [Fintype Y] (p : Law Y) (n : ℕ) : ℝ :=
  finiteLabelBestMass p - (Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => p.mass (empiricalLabelMode s))

theorem Law.expect_error_label {Y : Type*} [Fintype Y] (p : Law Y) (y : Y) :
    p.expect (error y) = 1 - p.mass y := by
  have he : error y = (fun z => (1 : ℝ)-(if z=y then 1 else 0)) := by
    funext z
    by_cases hz : z = y
    · subst z
      simp [error]
    · simp [error,hz,Ne.symm hz]
  rw [he,Law.expect_sub,Law.expect_const]
  simp [Law.expect,mul_ite]

theorem finiteLabelBestMass_attained {Y : Type*} [Fintype Y] [Nonempty Y] (p : Law Y) :
    ∃ y, finiteLabelBestMass p = p.mass y := by
  obtain ⟨y,hy⟩ := (Set.range_nonempty (f := p.mass)).csSup_mem (Set.toFinite _)
  exact ⟨y,hy.symm⟩

theorem labelMass_le_finiteLabelBestMass {Y : Type*} [Fintype Y] (p : Law Y) (y : Y) :
    p.mass y ≤ finiteLabelBestMass p := le_csSup ((Set.toFinite _).bddAbove) ⟨y,rfl⟩

theorem finiteModalRegret_bounds {Y : Type*} [Fintype Y] [Nonempty Y] (p : Law Y) (n : ℕ) :
    0 ≤ finiteModalRegret p n ∧ finiteModalRegret p n ≤ 1 := by
  obtain ⟨y,hy⟩ := finiteLabelBestMass_attained p
  have h₀ := (Law.pi (fun _ : Fin (n+1) => p)).expect_nonneg _ (fun s => p.mass_nonneg (empiricalLabelMode s))
  have h₁ := (Law.pi (fun _ : Fin (n+1) => p)).expect_mono (fun s => labelMass_le_finiteLabelBestMass p (empiricalLabelMode s))
  rw [Law.expect_const] at h₁
  unfold finiteModalRegret
  exact ⟨sub_nonneg.mpr h₁, (sub_le_self _ h₀).trans (hy.trans_le (p.mass_le_one y))⟩

theorem finiteLabelBestMass_permuted {Y : Type*} [Fintype Y] (p : Law Y) (σ : Equiv.Perm Y) :
    finiteLabelBestMass (permutedLabelLaw p σ) = finiteLabelBestMass p := by
  unfold finiteLabelBestMass
  congr 1
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨σ z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨σ.symm z,by simp [permutedLabelLaw]⟩

/-- A joint law whose inputs are all the chosen anchor. -/
def fixedInputLaw {X Y : Type*} [Fintype X] [Fintype Y] (x : X) (p : Law Y) : Law (X × Y) :=
  p.map (fun y => (x,y))

theorem fixedInput_populationLoss {X Y : Type*} [Fintype X] [Fintype Y] (x : X) (p : Law Y) (h : X → Y) :
    populationLoss (fixedInputLaw x p) h = 1 - p.mass (h x) := by
  unfold populationLoss fixedInputLaw
  rw [Law.expect_map]
  exact p.expect_error_label (h x)

theorem fixedInput_expectedLoss {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (x : X) (p : Law Y) (A : Learner X Y n) :
    expectedLoss (fixedInputLaw x p) A =
      1 - (Law.pi (fun _ : Fin n => p)).expect (fun s => p.mass (A (fun i => (x,s i)) x)) := by
  unfold expectedLoss fixedInputLaw
  rw [← Law.map_pi,Law.expect_map]
  change (Law.pi (fun _ : Fin n => p)).expect (fun s => populationLoss (fixedInputLaw x p) (A (fun i => (x,s i)))) = _
  simp only [fixedInput_populationLoss,Law.expect_sub,Law.expect_const]

theorem fixedInput_bestConstantLoss {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (x : X) (p : Law Y) :
    sInf (populationLoss (fixedInputLaw x p) '' constantConcepts X Y) = 1 - finiteLabelBestMass p := by
  obtain ⟨y,hy⟩ := finiteLabelBestMass_attained p
  have hmem : 1 - finiteLabelBestMass p ∈ populationLoss (fixedInputLaw x p) '' constantConcepts X Y :=
    ⟨fun _ => y, ⟨y,rfl⟩, by rw [fixedInput_populationLoss,hy]⟩
  have hlo : ∀ a ∈ populationLoss (fixedInputLaw x p) '' constantConcepts X Y, 1 - finiteLabelBestMass p ≤ a := by
    rintro _ ⟨f,hf,rfl⟩
    rw [fixedInput_populationLoss]
    exact sub_le_sub_left (labelMass_le_finiteLabelBestMass p (f x)) 1
  exact le_antisymm (csInf_le ⟨_,hlo⟩ hmem) (le_csInf ⟨_,hmem⟩ hlo)

/-- Every finite label mass vector gives a lower bound on the constant class's
minimax excess, with no slack from choosing an adverse permutation. -/
theorem finiteModalRegret_le_agnosticRisk_constants {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (x : X) (p : Law Y) (n : ℕ) : finiteModalRegret p n ≤ agnosticRisk (constantConcepts X Y) (n+1) := by
  let y := Classical.choice ‹Nonempty Y›
  have hH : (constantConcepts X Y).Nonempty := ⟨fun _ => y, y, rfl⟩
  unfold agnosticRisk
  apply le_csInf
  · refine ⟨1,fun _ _ => y,fun q => ?_⟩
    have h₁ : expectedLoss q (fun _ : LabeledSample X Y (n+1) => fun _ => y) ≤ 1 :=
      (Law.pi _).expect_le_one _ (fun _ => q.expect_le_one _ (fun z => error_le_one y z.2))
    have h₂ : 0 ≤ sInf (populationLoss q '' constantConcepts X Y) := by
      apply le_csInf (hH.image _)
      rintro _ ⟨f,_,rfl⟩
      exact q.expect_nonneg _ (fun z => error_nonneg (f z.1) z.2)
    unfold agnosticExcess
    linarith
  · rintro v ⟨A,hA⟩
    obtain ⟨σ,hσ⟩ := exists_permutation_accuracy_le_mode p (fun s => A (fun i => (x,s i)) x)
    have hq := hA (fixedInputLaw x (permutedLabelLaw p σ))
    rw [agnosticExcess, fixedInput_expectedLoss, fixedInput_bestConstantLoss, finiteLabelBestMass_permuted] at hq
    unfold finiteModalRegret
    linarith

end LeanPapers.DirectSums.Risk
