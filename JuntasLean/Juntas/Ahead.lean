import Juntas.TimedValidation

/-! Put the hold-out block before training so no stopped run reads
past its own budget. The change is distribution preserving. -/
noncomputable section
namespace Juntas.Clock
variable {Y : Type} {B : ℕ}

def first (z : Runs Y B) (i : Fin 400) := z ⟨i.val,by omega⟩

def later (z : Runs Y B) (i : Fin B) := z ⟨400+i.val,by omega⟩

def front (B : ℕ) (z : Runs Y B) := z ∘ Fin.cast (Nat.add_comm 400 B)

theorem first_front (z : Runs Y B) : first z = front B z ∘ Fin.castAdd B := rfl

theorem later_front (z : Runs Y B) : later z = front B z ∘ Fin.natAdd 400 := rfl

theorem pre_first {t : ℕ} (h : t ≤ B) (z : Runs Y B) :
    first (z ∘ Fin.castLE (Nat.add_le_add_right h 400)) = first z := rfl

theorem pre_later {t : ℕ} (h : t ≤ B) (z : Runs Y B) :
    later (z ∘ Fin.castLE (Nat.add_le_add_right h 400)) = later z ∘ Fin.castLE h := rfl

variable [Fintype Y]

theorem iid_cast {a b : ℕ} (h : a = b) (μ : Law Y) :
    (μ.iid b).map (fun z => z ∘ Fin.cast h) = μ.iid a := by
  subst b
  apply Law.ext_mean
  intro f
  rw [Law.mean_map]
  rfl

theorem partition (μ : Law Y) (B : ℕ) :
    (μ.iid (B+400)).map (fun z => (first z,later z)) = (μ.iid 400).prodLaw (μ.iid B) := by
  rw [← Law.split_iid,← iid_cast (Nat.add_comm 400 B),Law.map_comp]
  rfl

theorem mean_partition (μ : Law Y) (B : ℕ)
    (f : (Fin 400 → Y) → (Fin B → Y) → ℝ) :
    (μ.iid (B+400)).mean (fun z => f (first z) (later z)) =
      (μ.iid B).mean (fun x => (μ.iid 400).mean fun y => f y x) := by
  have h := Law.mean_prod_comm (μ.iid 400) (μ.iid B) (fun z => f z.1 z.2)
  rw [← partition,Law.mean_map] at h
  exact h

end Juntas.Clock
