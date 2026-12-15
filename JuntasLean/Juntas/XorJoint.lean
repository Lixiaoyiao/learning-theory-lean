import Juntas.XorInterface
import Juntas.AssumptionP

/-! Both programs of Proposition 12 on the stated dimensions. -/
noncomputable section
open Filter
open scoped Classical Topology
namespace Juntas.XOR
open Decoding Trade
variable {u r m : ℕ} {s : ℝ}

abbrev Planted (u k : ℕ) := Algorithm (SupportIndex u) (xorRows u k)

def WinsAt (u k : ℕ) (B : Planted u k) :=
  ∃ _i : Nonempty (Weight (SupportIndex u) k), 1/2 < recovery k B

def Implements (A : PassiveMachine ((population u)^2) m) (r : ℕ) (s : ℝ)
    (F : RowInput u) (B : Planted u (weight r s)) :=
  ∀ h : ValidSize u r s,
    letI := h.count
    letI := h.reads m
    ∃ (V : Setup (population u) r s)
      (E : ExtraBook (appropriate h.1 h.fits) (3*u) (2*u)),
      F = distinguish (test_ok V A) E ∧ B = recover (test_ok V A) E

theorem programs (A : PassiveMachine ((population u)^2) m) (r : ℕ) (s : ℝ) :
    ∃ F B, Implements A r s F B := by
  by_cases h : ValidSize u r s
  · letI := h.count
    letI := h.reads m
    obtain ⟨V⟩ := setup_exists h.2
    obtain ⟨E⟩ := h.extra
    exact ⟨distinguish (test_ok V A) E,recover (test_ok V A) E,fun _ => ⟨V,E,rfl,rfl⟩⟩
  exact ⟨fun _ _ => 0,fun _ _ => Law.point ∅,fun h' => (h h').elim⟩

def reads (u r m : ℕ) (s : ℝ) := rowBudget u (blocks r s) (m+400)

theorem Implements.valid {A : PassiveMachine ((population u)^2) m}
    {F : RowInput u} {B : Planted u (weight r s)} (h : Implements A r s F B)
    (hn : ValidSize u r s) (hm : AdmissibleSamples (population u) r s m)
    {P : PAC.Concept ((population u)^2)} (hp : PAC.disjoint ((population u)^2) r ≤ P)
    (ha : passiveGood A P) :
    (∀ R, Test (F R)) ∧ (WinsAt u (weight r s) B ∨
      1/(40*reads u r m s) ≤ |Hardware.score u F|) := by
  letI := hn.count
  letI := hn.reads m
  letI := hn.nonempty
  obtain ⟨V,E,rfl,rfl⟩ := h hn
  have he := finite_12 (test_ok V A) E hn.1 (sparse_gap V A _ hn.2 hm hp ha)
  exact ⟨he.1,he.2.imp_left (fun h => ⟨hn.nonempty,h⟩)⟩

theorem pop_grows : Tendsto population atTop atTop :=
  tendsto_atTop_mono (f := id) (fun u => le_trans (by omega : u ≤ 8*u) (population_size _)) tendsto_id

variable {R M T : ℕ → ℕ} {v : ℕ → ℝ}

def sparsity (R : ℕ → ℕ) (v : ℕ → ℝ) := sparse R v ∘ population
def work (R M T : ℕ → ℕ) (v : ℕ → ℝ) (u : ℕ) :=
  Trade.measure (population u) (blocks (R (population u)) (v (population u))) (M (population u)) 0
    (T (population u))
def total (R M : ℕ → ℕ) (v : ℕ → ℝ) (u : ℕ) :=
  reads u (R (population u)) (M (population u)) (v (population u))

theorem regime (h : Sequence R v) : Regime (sparsity R v) := by
  refine ⟨h.weight_grows.comp pop_grows,?_⟩
  filter_upwards [pop_grows.eventually h.sparse_legal] with u hu
  rw [population,Nat.log_pow (by decide)] at hu
  exact hu

theorem total_bound (u : ℕ) : total R M v u ≤ 1728*population u*work R M T v u := by
  have hh : u ≤ population u := le_trans (by omega : u ≤ 8*u) (population_size _)
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 1728 hh)
  unfold work Trade.measure
  rw [pow_zero,mul_one]
  have he := Nat.mul_le_mul_right (blocks (R (population u)) (v (population u)))
    (show M (population u)+400 ≤ M (population u)+checkCount 0+2000 by omega)
  exact he.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem fast_work (h : Sequence R v) (ht : Fast (learnerScale R v) T)
    (hm : ∀ᶠ N in atTop, M N ≤ T N) (p : ℕ) :
    AtRate (sparsity R v) 0 (fun u => ((work R M T v u)^p:ℕ)) := by
  have hz : Little (fun _ => ((0:ℕ):ℝ)) (learnerScale R v) := by
    simp only [Nat.cast_zero]; exact h.zero_queries
  exact as_rate ((h.resource (ht.mono hm) hz ht p).comp pop_grows)

theorem fast_rows (h : Sequence R v) (ht : Fast (learnerScale R v) T)
    (hm : ∀ᶠ N in atTop, M N ≤ T N) :
    AtRate (sparsity R v) 0 (fun u => (total R M v u:ℝ)) := by
  have hw : AtRate (sparsity R v) 0 (fun u => (work R M T v u:ℝ)) := by
    simpa only [pow_one] using fast_work h ht hm 1
  have he := (((regime h).constant 1728).mul_zero (regime h).population).mul_zero hw
  refine he.le (Eventually.of_forall fun _ => by positivity) ?_
  exact Eventually.of_forall fun u => by exact_mod_cast total_bound (R:=R) (M:=M) (T:=T) (v:=v) u

end Juntas.XOR
