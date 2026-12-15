import Juntas.SignedGrid
import Juntas.FairBook
import Juntas.PriceBounds

/-! One signed table for a 512-bit word suffices for the entire
unused part of the public matrix. In particular, the table never
ranges over all strings of length 512 times the number of columns. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
namespace Signed
variable {X Y : Type} [Fintype X] [Fintype Y] {μ ν : Law X} {op : X → X → X}
    (S : Signed op μ ν)

theorem sample_transport (e : X ≃ Y) (m : Y → Y → Y)
    (h : ∀ x y, e (op x y) = m (e x) (e y)) :
    (S.transport e m h).sample = S.sample.map e := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [equiv_weight e S.sample]
  change |(S.transport e m h).k (e x)| / absMass (S.transport e m h).k = _
  rw [S.transport_mass]
  simp only [transport,Equiv.symm_apply_apply]
  rfl

end Signed

namespace Decoding
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : Codec K) {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1} (hη : η < 1/2)
    {u d : ℕ}

abbrev SignKit (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2) (d : ℕ) :=
  Sampling.Book (correction Bits h₀ h₁ hη).sample (1+2*d*512)

theorem signed_kit (hu : 512 ≤ u) (hr : rate u < 1/2) :
    Nonempty (SignKit (rate_positive u).le (rate_bound u) hr (3*u)) := by
  have hd : 2 < 2^(3*u) := by
    exact lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : (1/(1-2*rate u))^Fintype.card Bits ≤ 2 := by
    rw [Fintype.card_fin]
    exact inverse_bound hu
  obtain ⟨M,hM,hb,hg⟩ := corr_grid (rate_positive u).le (rate_bound u) hr rfl hd he
  rw [Fintype.card_fin] at hb
  exact Sampling.book (zeros _) hg hM hb

variable (W : SignKit h₀ h₁ hη d)
    (O : Type) [Fintype O] [DecidableEq O]

def drawSign (j : ℕ) :=
  (Law.piLaw fun _ : O => W.output j).map (wordIsom c O)

omit [DecidableEq K] in
theorem draw_sign_close (j : ℕ) :
    Close (Fintype.card O * (1/(2:ℝ)^j)) (drawSign c hη W O j)
      (fieldCorrection c O h₀ h₁ hη).sample := by
  erw [fieldCorrection,(signedRow O h₀ h₁ hη).sample_transport (wordIsom c O) (· + ·)
    (wordIsom_shift c),row_sampling]
  exact (W.repeated O j).map _

end Decoding
end Juntas
