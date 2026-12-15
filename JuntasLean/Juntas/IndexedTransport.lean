import Juntas.TransportLimits
import Juntas.FairSampling
import Juntas.CommonDenominator
import Juntas.Table
import Juntas.MGF

/-! Either a compressed or a direct public affine encoder, with the
actual map specified by the images of the basis and the translation.
The construction needs only the error distribution. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q d D : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
  {σ : Noise E B} (m : Moduli B C H q)

structure FiberTable (σ : Noise E B) (q H d : ℕ) [NeZero q] (b : Bool) where
  I : Type
  [entries : Fintype I]
  maps : I → Nine (ZMod q) → Nine (ZMod q)
  π : Law I
  M : ℕ
  size : Fintype.card I ≤ listLength q
  affine : ∀ i, IsAffine (maps i)
  positive : 0 < M
  bits : M ≤ 2^codeBits q d
  grid : Grid M π
  exactLaw : ∀ x, (π.bind (fun i => (nineLaw σ).map (fun e => maps i (input9 σ q e)))).w x =
    if label H x = b then 2/(q^9:ℝ) else 0

attribute [instance] FiberTable.entries

include m in
theorem tables_exist (h : Grid D σ.μ) (hd : 0 < D) (hd' : D ≤ 2^d)
    (hp : 1/(2*C:ℝ) ≤ σ.p) :
    Nonempty (∀ b, FiberTable σ q H d b) := by
  have he (b) : Nonempty (FiberTable σ q H d b) := by
    obtain ⟨I,i,f,π,M,hc,ha,hM,hb,hπ,hh⟩ := compact_transport m h hd hd' hp b
    exact ⟨⟨I,f,π,M,hc.trans (simple_length q),ha,hM,
      hb.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),hπ,hh⟩⟩
  exact ⟨fun b => Classical.choice (he b)⟩

namespace FiberTable
variable {b : Bool} (T : FiberTable σ q H d b)

def pick := T.π.map T.maps

theorem pick_good (L) (h : 0 < T.pick.w L) : IsAffine L := by
  by_contra hn
  have he (i) : T.maps i ≠ L := fun ht => hn (ht ▸ T.affine i)
  simp [pick,Law.map_w,Law.prob,he] at h

theorem table_mean (f : Nine (ZMod q) → ℝ) :
    T.pick.mean (fun L => (nineLaw σ).mean fun e => f (L (input9 σ q e))) =
      2 / Fintype.card (Nine (ZMod q)) * fiber H b f := by
  let K (i) := (nineLaw σ).map (fun e => T.maps i (input9 σ q e))
  refine Eq.trans (b := (T.π.bind K).mean f) ?_ ?_
  · simp only [pick,K,Law.mean_map,Law.mean_bind]
  rw [Law.mean,nine_card,Nat.cast_pow,fiber,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold K
  rw [T.exactLaw]
  split <;> simp

theorem code_exact (i : T.I) :
    (frame9 q).evaluate ((frame9 q).code (T.maps i)) = T.maps i :=
  (frame9 q).evaluate_code (T.affine i)

theorem samples (t : ℕ) :
    ∃ (x : T.I) (n : T.I → ℕ) (_h : NeZero T.M),
      Nat.clog 2 T.M ≤ codeBits q d ∧
      (∀ i, n i ≤ T.M) ∧
      (∀ k, Sampling.comparisons n univ.toList k ≤ listLength q) ∧
      Close (1/(2:ℝ)^t) ((Law.uniform _).map
        (fun z => (frame9 q).evaluate ((frame9 q).code
          (T.maps (Sampling.rejectTable T.M t x n z))))) T.pick := by
  obtain ⟨x,_⟩ := T.π.exists_positive
  letI h : NeZero T.M := ⟨T.positive.ne'⟩
  obtain ⟨n,hn,hc,he⟩ := Sampling.capped_draw T.grid x t
  refine ⟨x,n,h,Nat.clog_le_of_le_pow T.bits,hn,fun k => (hc k).trans T.size,?_⟩
  simp only [T.code_exact]
  have ht := he.map T.maps
  rw [Law.map_comp] at ht
  exact ht

end FiberTable

def compressed (T : ∀ b, FiberTable σ q H d b) :
    ExactCode (nineLaw σ) (input9 σ q) (label H) where
  pick b := (T b).pick
  good b := (T b).pick_good
  joint g := by
    have hh : fiber H false (fun x => g x false) + fiber H true (fun x => g x true) =
        ∑ x, g x (label H x) := by
      unfold fiber
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      cases label H x <;> simp
    rw [Law.mean_uniform,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,
      (T true).table_mean (fun x => g x true),(T false).table_mean (fun x => g x false),
      avg,← hh]
    ring

end Juntas.LWE
