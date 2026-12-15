import Juntas.Merge
import Juntas.Bridge
import Juntas.ErrorLaw

/-! The threshold learner is supplied ordinary points cut from the
sparse parity tape. Its simulator uses one common public recentring. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q : ℕ} [NeZero C] [NeZero q] {J α : Type}
  [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

def shiftDown (a : ℤ) : Equiv.Perm (Response J q) :=
  Equiv.addRight (0,-(a:ZMod q))

theorem shift_lump {k L : ℕ} (μ : Law (Small L)) (σ : Noise (Small (halfRange L k)) B)
    (a : ℤ) (hμ : σ.μ = lumpTable μ k) (ha : ∀ x, σ.digit x = x.val-a)
    (S : Finset J) (hS : S.card = k) :
    (sparse (μ.map (fun x => (x.val:ZMod q))) S).map (shiftDown a) =
      noisyRows σ.μ (toRing σ q) S := by
  apply Law.ext_mean
  intro g
  rw [sparse,lump_eq,hS,lump_table_eq,← hμ,noisyRows,noisyRows,Law.mean_map,Law.mean_bind,
    Law.mean_map,Law.mean_bind]
  apply congrArg σ.μ.mean
  funext e
  rw [Law.mean_map,Law.mean_map]
  apply congrArg (Law.uniform (J → ZMod q)).mean
  funext A
  apply congrArg g
  change (A + 0, (∑ j ∈ S, A j) + (e.val:ZMod q) + -(a:ZMod q)) = _
  simp only [add_zero,toRing,ha,Int.cast_add,Int.cast_neg,sub_eq_add_neg,add_assoc]

def nineCut : Fin 3 × Fin 3 ≃ Fin 9 := Fintype.equivOfCardEq (by simp)

def rowBundle (J : Type) (q : ℕ) (a : ℤ) :
    (Fin 9 → Response J q) ≃ Rows (Nine (ZMod q)) J :=
  ((Equiv.piCongrRight fun _ => shiftDown a).trans (Law.cut nineCut)).trans
    (packNine (ZMod q) J)

theorem bundle_law (ν : Law (Response J q)) (a : ℤ)
    {E : Type} [Fintype E] (σ : Noise E B) (S : Finset J)
    (he : ν.map (shiftDown a) = noisyRows σ.μ (toRing σ q) S) :
    (ν.iid 9).map (rowBundle J q a) =
      noisyRows (nineLaw σ) (input9 σ q) S := by
  have h : ((ν.map (shiftDown a)).iid 9).map (Law.cut nineCut) =
      ((ν.map (shiftDown a)).iid 3).iid 3 := Law.iid_cut _ _
  have hh := pack_nine_law σ.μ (toRing σ q) S
  rw [← he,← h,Law.iid_map,Law.map_comp,Law.map_comp] at hh
  exact hh

variable (m : Moduli B C H q)
include m in
theorem finite_simulator {L b k : ℕ} (μ : Law (Small L)) (hb : q = 2^b)
    (hsize : 9*b*(Fintype.card J+1) ≤ Fintype.card α) (hB : 2*halfRange L k ≤ B) :
    ∃ (K : (Fin 9 → Response J q) → Law (Example (Cube α)))
      (f : Finset J → Cube α → Bool),
      ((Law.uniform _).iid 9).bind K = Law.uniform _ ∧
      ∀ S, S.card = k → IsJunta (f S) (9*b*(k+1)) ∧
        ((sparse (μ.map (fun x => (x.val:ZMod q))) S).iid 9).bind K = labeled (f S) := by
  obtain ⟨σ,a,hμ,hp,ha⟩ := recenter (lumpTable μ k) hB m.bound
  obtain ⟨K,F,hN,hP⟩ := simulate_nine m hp hb hsize
  refine ⟨K ∘ rowBundle J q a,F,?_,?_⟩
  · have h := Law.bind_map ((Law.uniform (Response J q)).iid 9) (rowBundle J q a) K
    rw [Law.mass_iid_uniform,Law.map_equiv_uniform,hN] at h
    rw [Law.mass_iid_uniform]
    exact h.symm
  intro S hS
  have he := shift_lump (q := q) μ σ a hμ ha S hS
  have hl := bundle_law _ a σ S he
  refine ⟨by simpa [hS] using (hP S).1,?_⟩
  have ht := (hP S).2
  rw [← hl,Law.bind_map] at ht
  exact ht

end Juntas.LWE
