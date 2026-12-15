import Juntas.TableBits
import Juntas.Bernoulli

/-! Denominator bound for the unique balancing center law. This
applies to any rational error kernel with the column estimate. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X I : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype I] [DecidableEq I]
    {D d : ℕ} {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem coin_grid (hd : 0 < D) (he : η = 1/D) : Grid D (coin η h₀ h₁) := by
  rintro (_|_)
  · refine ⟨D-1,?_⟩
    rw [Nat.cast_sub hd,Nat.cast_one]
    simp only [coin,Bool.false_eq_true,if_false,he]
    field_simp
  exact ⟨1,by simp [coin,he]⟩

theorem error_grid (he : η = 1/(2:ℝ)^d) :
    Grid (2^(d*Fintype.card I)) (errors I η h₀ h₁) := by
  rw [pow_mul]
  exact Grid.pi (fun _ => coin_grid h₀ h₁ (by positivity) (by simpa using he))

theorem uniform_bits (K : X → Law X) (hd : 0 < D) (hd' : D ≤ 2^d)
    (hk : ∀ i, Grid D (K i)) (π : Law X) (he : π.bind K = Law.uniform _)
    (hc : CloseColumns (fun i => (K i).w)) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(Mixtures.bits (Fintype.card X) d (Fintype.card X)) ∧ Grid B π := by
  have hg : Grid (Fintype.card X) (π.bind K) := by rw [he]; exact uniform_grid _
  have hn : ∀ v, Mixtures.Null K v → v = 0 := by
    intro v hv
    apply hc.injective
    rw [map_zero]
    exact funext hv
  obtain ⟨B,hb,hl,hr⟩ := Mixtures.mixture_grid π hd Fintype.card_pos hk hg hn
  exact ⟨B,hb,hl.trans (Mixtures.denominator_le hd' Nat.lt_two_pow_self.le _),hr⟩

theorem balanced_bits (K : X → Law X) (hd : 0 < D) (hd' : D ≤ 2^d)
    (hk : ∀ i, Grid D (K i)) (hc : CloseColumns (fun i => (K i).w)) :
    ∃ π : Law X, (∀ i, 0 < π.w i) ∧ π.bind K = Law.uniform _ ∧
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(Mixtures.bits (Fintype.card X) d (Fintype.card X)) ∧ Grid B π := by
  obtain ⟨π,hp,he⟩ := balanced_prior K hc
  exact ⟨π,hp,he,uniform_bits K hd hd' hk π he hc⟩

end Juntas
