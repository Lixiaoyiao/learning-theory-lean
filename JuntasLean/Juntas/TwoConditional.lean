import Juntas.PairReader
import Juntas.AssumptionH

/-! Conditional lower bounds for each observation model. The
independent tape cap is derived from the correlated learner's own
bound. The reduction is quantified over a uniform implementation
of the simulation and the specified LWE distinguisher. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Pairing
open LWE

abbrev PairFamily (M : ℕ → ℕ) := ∀ n, PairMachine n (M n)

variable {α β c : ℝ} {mode : Mode} {T M : ℕ → ℕ}
    {A : PairFamily M} {C : LweModel} {P : ∀ n, PAC.Concept n}

def ImplementsAt (mode : Mode) (α : ℝ) (d m : ℕ)
    (A : PairMachine (inputLength α d) m) (F : SourceTest d) :=
  ∃ (_h : NeZero ((columnsAt α d).choose (sparsityAt α d)))
    (W : Reader mode (correlation α (inputLength α d)) (inputLength α d)
      (coreSize α d) (capTrials α d) m)
    (V : Device d (coreSize α d) (sparsityAt α d) (columnsAt α d)),
    F = W.distinguish A V

theorem adapter_exists (mode : Mode) {d m : ℕ} (hd : Large α d) (h₆ : 6 ≤ d)
    (A : PairMachine (inputLength α d) m) :
    ∃ F, ImplementsAt mode α d m A F := by
  have h₀ : 0 ≤ correlation α (inputLength α d) := by unfold correlation; positivity
  have h₁ : correlation α (inputLength α d) ≤ 1 := by
    unfold correlation
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  letI hn : NeZero ((columnsAt α d).choose (sparsityAt α d)) :=
    ⟨Nat.choose_ne_zero hd.sparsity.2.1⟩
  obtain ⟨W⟩ := reader_exists mode h₀ h₁ hd.fits hd.rejection (capTrials α d) m
  obtain ⟨V⟩ := device_exists (n := coreSize α d) (N := columnsAt α d)
    (d := d) (k := sparsityAt α d) h₆ hd.sparsity.2.2 le_rfl
  exact ⟨W.distinguish A V,hn,W,V,rfl⟩

structure ViaCore (C : LweModel) (mode : Mode) (α : ℝ)
    (A : PairFamily M) (T : ℕ → ℕ) where
  F : ∀ d, SourceTest d
  reader : ∀ᶠ d in atTop,
    ImplementsAt mode α d (M (inputLength α d)) (A (inputLength α d)) (F d)
  cost : C.PolynomialIn F (workSize (inputLength α) (T ∘ inputLength α))

def Good (mode : Mode) (α : ℝ) (A : PairFamily M) (P : ∀ n, PAC.Concept n) :=
  ∀ᶠ n in atTop, (A n).learns mode (correlation α n) (P n)

theorem rule_out (V : ViaCore C mode α A T) (hh : H C β c)
    (ha : 0 < α) (ha' : α ≤ 1) (hc : 1 ≤ c)
    (hb : 0 < β) (hb' : β ≤ 1)
    (hn : Below β (inputLength α)) (ht : Below β (T ∘ inputLength α))
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) :
    ¬ Good mode α A P := by
  intro hA
  apply hh.excludes hb hn ht V.cost
  have hg := inputLength_tends ha ha'
  have hM := (ht.subexp hb').mono (g := M ∘ inputLength α) (hg.eventually hm)
  have he := shrink_eventually ((rejection_decay ha ha').times hM).tendsto
    (by norm_num : (0:ℝ)<1/20)
  have hr := ready_pairs hc ha ha' (core_read_small ha ha' hM)
  filter_upwards [V.reader,hg.eventually hp,hg.eventually hA,hr,he] with d hd hp' hA' hr' he'
  obtain ⟨_,W,Y,hF⟩ := hd
  rw [hF]
  rw [show Nat.log 2 (inputLength α d) = lengthAt α d by
    rw [inputLength,Nat.log_pow (by decide)]] at hp'
  exact fixed_to_uniform (W.separates _ Y hr' he' hp' hA') (by norm_num)

theorem lower_bound_2 (V : ViaCore C mode α A T) (hh : H C 1 c)
    (ha : 0 < α) (ha' : α ≤ 1) (hc : 1 ≤ c)
    (ht : Fast (rateScale α) T) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Good mode α A P :=
  rule_out V hh ha ha' hc (by norm_num) le_rfl
    (below_one (small_input ha ha')) (below_one (clock_small ha ha' ht)) hm hp

theorem polynomial_lower_2 (V : ViaCore C mode α A T) (hh : H C β c)
    (ha : 0 < α) (ha' : α ≤ 1) (hc : 1 ≤ c)
    (hb : 1/(1+α) < β) (hb' : β ≤ 1)
    (ht : Poly T) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.junta n (Nat.log 2 n) ≤ P n) : ¬ Good mode α A P :=
  rule_out V hh ha ha' hc (lt_trans (by positivity) hb) hb'
    (input_below ha ha' hb)
    (compose_poly ht (inputLength_tends ha ha') (input_below ha ha' hb)
      (lt_trans (by positivity) hb)) hm hp

end Juntas.Pairing
