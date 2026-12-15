import Juntas.RunningTime

/-! A common fixed-polynomial bound, with constants absorbed for
sufficiently large input sizes. -/
noncomputable section
open Filter
namespace Juntas

def Poly (T : ℕ → ℕ) := ∃ p : ℕ, ∀ᶠ n in atTop, T n ≤ n^p

namespace Poly
variable {f g : ℕ → ℕ}

theorem bound (c : ℕ) : Poly (fun n => n^c) := ⟨c,Eventually.of_forall (fun _ => le_rfl)⟩
theorem index : Poly (fun n => n) := by simpa using bound 1
theorem const (c : ℕ) : Poly (fun _ => c) :=
  ⟨1,(eventually_ge_atTop c).mono (fun _ h => by simpa using h)⟩

theorem mono (hf : Poly f) (hg : ∀ᶠ n in atTop, g n ≤ f n) : Poly g := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,(hp.and hg).mono fun _ h => h.2.trans h.1⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n*g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,?_⟩
  filter_upwards [hp,hq] with n h₁ h₂
  rw [pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem pow (hf : Poly f) (k : ℕ) : Poly (fun n => f n^k) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p*k,hp.mono fun n hn => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hn _

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n+g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  apply ((const 2).mul (bound (max p q))).mono
  filter_upwards [hp,hq,eventually_ge_atTop 1] with n h₁ h₂ hn
  have := h₁.trans (Nat.pow_le_pow_right hn (le_max_left p q))
  have := h₂.trans (Nat.pow_le_pow_right hn (le_max_right p q))
  omega

theorem comp (hf : Poly f) (hg : Poly g) (ht : Tendsto g atTop atTop) : Poly (f ∘ g) := by
  obtain ⟨p,hp⟩ := hf
  exact (hg.pow p).mono (ht.eventually hp)

theorem fast {a : ℕ → ℝ} (hf : Poly f) (ha : Tendsto a atTop atTop)
    (h : Fast a (fun n => n)) : Fast a f := by
  obtain ⟨p,hp⟩ := hf
  exact (h.pow p ha).mono hp

end Poly
end Juntas
