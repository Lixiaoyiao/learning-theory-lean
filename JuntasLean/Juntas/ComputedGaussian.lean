import Juntas.IntegerTable
import Juntas.Truncated
import Juntas.GaussCoefficients
import Juntas.FairSampling

/-! A bounded, rational-arithmetic finite Gaussian. Its observable
distribution is compared directly with the wrapped countable law.
All random input consists of p+1 fair bits. -/
open Finset
namespace Juntas.Numeric
open Gaussian Sampling
variable {L p : ℕ} {V : ℚ}

def table (V : ℚ) (p L : ℕ) (i : Small L) : ℚ := coeff V p L i.val

noncomputable def probabilities (V : ℚ) (p L : ℕ) (x : Small L) : ℚ :=
  table V p L x / ∑ i, table V p L i

noncomputable def tickets (V : ℚ) (p L : ℕ) :=
  counts (probabilities V (p+1) L) (⟨0,by simp⟩ : Small L) (2^(p+1))

noncomputable section
def resulting (V : ℚ) (p L : ℕ) :=
  (Law.uniform _).map (fairTable (p+1) (zeroSmall L) (tickets V p L))

theorem table_weights (V : ℚ) (p L : ℕ) :
    Weights (fun i => (table V p L i:ℝ)) where
  nonneg i := by exact_mod_cast (coeff_range V p L i.val).1
  unit := ⟨zeroSmall L,by simp [table,coeff,zeroSmall]⟩

theorem table_close (hV : 1 ≤ V) (p L : ℕ) :
    Close (Fintype.card (Small L)*delta p)
      (finiteGauss V L) (table_weights V p L).normalize :=
  (raw_weight V L).stable _ (fun i => coeff_bound hV p i)

theorem tickets_law (V : ℚ) (p L : ℕ) :
    Grid (2^(p+1)) (resulting V p L) ∧
      Close (Fintype.card (Small L) / (2:ℝ)^(p+1))
        (table_weights V (p+1) L).normalize (resulting V p L) := by
  have hp (x : Small L) : (table_weights V (p+1) L).normalize.w x =
      (probabilities V (p+1) L x:ℝ) := by
    simp only [Weights.normalize,probabilities,Rat.cast_div,Rat.cast_sum]
  obtain ⟨ν,hν,hc⟩ := count_approx _ hp (zeroSmall L) (by positivity : 0 < (2:ℕ)^(p+1))
  have he : resulting V p L = ν := by
    have h := lookup_law (tickets V p L) (zeroSmall L) ν hν
    rw [← Law.map_equiv_uniform (decodeBits (p+1)),Law.map_comp] at h
    exact h
  rw [he]
  exact ⟨fun x => ⟨_,hν x⟩,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc⟩

theorem computed_finite (hv : 1 ≤ V) (p L : ℕ) :
    Close ((2*L+1:ℕ)/(2:ℝ)^p) (finiteGauss V L) (resulting V p L) := by
  refine ((table_close hv (p+1) L).trans (tickets_law V p L).2).weaken ?_
  rw [delta_eq,card_small,pow_succ]
  exact le_of_eq (by ring)

theorem computed_gaussian (hv : 1 ≤ V) (p L q : ℕ) [NeZero q]
    (hp : 0 < (V:ℝ)) :
    Close (cutLoss (V:ℝ) L + (2*L+1:ℕ)/(2:ℝ)^p)
      (wrap hp q) ((resulting V p L).map (fun x => (x.val:ZMod q))) := by
  exact (finite_close hp (by exact_mod_cast hv) L (fun z => (z:ZMod q))).trans
    ((computed_finite hv p L).map _)

end
end Juntas.Numeric
