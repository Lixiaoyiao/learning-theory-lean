import Juntas.SmallSolution

/-! Bits required for a stochastic table obtained by an exact
mixture. The support bound and denominator bound depend only on
the number of output equations and their encoded coefficients. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Mixtures

def bits (m d e : ℕ) := m*m + (m + 2*d)*m + e

theorem denominator_le {D E d e : ℕ} (hd : D ≤ 2^d) (he : E ≤ 2^e) (m : ℕ) :
    denominator m D E ≤ 2^bits m d e := by
  have hm : m ≤ 2^m := Nat.lt_two_pow_self.le
  have ha := (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm m)
  have hb := Nat.pow_le_pow_left (Nat.mul_le_mul hm (Nat.pow_le_pow_left hd 2)) m
  rw [← pow_mul] at ha
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm d 2] at hb
  rw [bits,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) he

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {D E : ℕ}

theorem compact (μ : Law X) (K : X → Law Y) (ok : X → Prop)
    (h : ∀ x, 0 < μ.w x → ok x)
    (hd : 0 < D) (he : 0 < E) (hK : ∀ i, Grid D (K i)) (hν : Grid E (μ.bind K)) :
    ∃ (I : Type) (_i : Fintype I) (f : I → X) (π : Law I) (B : ℕ),
      Fintype.card I ≤ Fintype.card Y ∧ (∀ i, ok (f i)) ∧
      0 < B ∧ B ≤ denominator (Fintype.card Y) D E ∧
      Grid B π ∧ π.bind (K ∘ f) = μ.bind K := by
  obtain ⟨I,i,f,π,hf,hb,hn⟩ := minimal K ok μ h
  have hg : Grid E (π.bind (K ∘ f)) := by rw [hb]; exact hν
  obtain ⟨B,h₀,hb',hπ⟩ := mixture_grid π hd he (fun i => hK (f i)) hg hn
  exact ⟨I,i,f,π,B,coeff_rank hd hn,hf,h₀,hb',hπ,hb⟩

theorem bounded_mix (μ : Law X) (K : X → Law Y) (ok : X → Prop)
    (h : ∀ x, 0 < μ.w x → ok x)
    (hd : 0 < D) (he : 0 < E) (hK : ∀ i, Grid D (K i)) (hν : Grid E (μ.bind K)) :
    ∃ (π : Law X) (B : ℕ), 0 < B ∧ B ≤ denominator (Fintype.card Y) D E ∧
      Grid B π ∧ (∀ x, 0 < π.w x → ok x) ∧ π.bind K = μ.bind K := by
  obtain ⟨I,i,f,π,B,_,hf,h₀,hb,hπ,heq⟩ := compact μ K ok h hd he hK hν
  refine ⟨π.map f,B,h₀,hb,hπ.map _,?_,?_⟩
  · intro x hx
    by_contra hn
    have hne (j : I) : f j ≠ x := fun h => hn (h ▸ hf j)
    simp [Law.map_w,Law.prob,hne] at hx
  rw [Law.bind_map]
  exact heq

end Juntas.Mixtures
