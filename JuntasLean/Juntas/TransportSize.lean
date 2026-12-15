import Juntas.AffineIndices
import Juntas.TableBits
import Juntas.RationalTransport

/-! Quantitative version of the rational table assertion in Lemma 14.
Only q^9 positive maps are needed, each of them specified by 90
residues, with a common denominator of polynomial bit size. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q D d : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    {σ : Noise E B} (m : Moduli B C H q)

theorem grid_nine (h : Grid D σ.μ) : Grid (D^9) (nineLaw σ) := by
  let T := D*(D*D)
  have ht := h.prod (h.prod h)
  rw [show D^9 = T*(T*T) by unfold T; ring]
  exact ht.prod (ht.prod ht)

def transportBits (q d : ℕ) := Mixtures.bits (q^9) (d*9) (q^9)

include m in
theorem compact_transport (h : Grid D σ.μ) (hd : 0 < D) (hd' : D ≤ 2^d)
    (hp : 1/(2*C:ℝ) ≤ σ.p) (b : Bool) :
    ∃ (I : Type) (_i : Fintype I) (f : I → Nine (ZMod q) → Nine (ZMod q))
      (π : Law I) (M : ℕ), Fintype.card I ≤ q^9 ∧ (∀ i, IsAffine (f i)) ∧
        0 < M ∧ M ≤ 2^transportBits q d ∧ Grid M π ∧
        ∀ x, (π.bind (fun i => (nineLaw σ).map (fun e => f i (input9 σ q e)))).w x =
          if label H x = b then 2/(q^9:ℝ) else 0 := by
  obtain ⟨μ,hμ,he⟩ := transport_pointwise m hp b
  let K (L : Nine (ZMod q) → Nine (ZMod q)) :=
    (nineLaw σ).map (fun e => L (input9 σ q e))
  have hk (L) : Grid (D^9) (K L) := (grid_nine h).map _
  have hz : Grid (q^9) (μ.bind K) := by
    intro x
    refine ⟨if label H x = b then 2 else 0,?_⟩
    unfold K
    rw [he,nine_card]
    split <;> simp
  have hq := NeZero.pos q
  obtain ⟨I,hi,f,π,M,hc,ha,hM,hb,hπ,hh⟩ :=
    Mixtures.compact μ K IsAffine hμ (by positivity) (by positivity) hk hz
  rw [nine_card] at hc hb
  have hu : D^9 ≤ 2^(d*9) := by rw [pow_mul]; exact Nat.pow_le_pow_left hd' _
  refine ⟨I,hi,f,π,M,hc,ha,hM,hb.trans (Mixtures.denominator_le hu
    (Nat.lt_two_pow_self.le) _),hπ,fun x => ?_⟩
  have ht := congrArg (fun ν => Law.w ν x) hh
  simp only [Function.comp_def,K] at ht
  rw [ht,he,nine_card,Nat.cast_pow]

theorem transport_cost (q d : ℕ) :
    transportBits q d ≤ 21*(q+d+1)^18 := by
  let n := q+d+1
  have hn : 1 ≤ n := by unfold n; omega
  have hq : q^9 ≤ n^9 := Nat.pow_le_pow_left (by unfold n; omega) _
  have hd : d ≤ n^9 := le_trans (by unfold n; omega : d ≤ n) (Nat.le_self_pow (by decide) n)
  have he : n^9 ≤ n^18 := Nat.pow_le_pow_right hn (by decide)
  have hh : q^9*q^9 ≤ n^18 := (Nat.mul_le_mul hq hq).trans_eq (by rw [← pow_add])
  have hx : (q^9+2*(d*9))*q^9 ≤ 19*n^18 := by
    refine le_trans (Nat.mul_le_mul (by omega : q^9+2*(d*9) ≤ 19*n^9) hq) ?_
    rw [mul_assoc,← pow_add]
  unfold transportBits Mixtures.bits
  change _ ≤ 21*n^18
  omega

end Juntas.LWE
