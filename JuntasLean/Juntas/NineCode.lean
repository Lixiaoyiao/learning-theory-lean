import Juntas.Fibers
import Juntas.WordBits

/-! The exact nine-equation simulation and its reduction to a test of
ordinary scalar sparse-secret equations. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    {σ : Noise E B} (m : Moduli B C H q)

include m in
theorem exact_nine_code (hp : 1/(2*C:ℝ) ≤ σ.p) :
    Nonempty (ExactCode (nineLaw σ) (input9 σ q) (label H)) := by
  choose ν hv he using affine_transport m hp
  refine ⟨⟨ν,hv,?_⟩⟩
  intro g
  have hh : fiber H false (fun x => g x false) + fiber H true (fun x => g x true) =
      ∑ x, g x (label H x) := by
    unfold fiber
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases label H x <;> simp
  rw [Law.mean_uniform,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,
    he true (fun x => g x true),he false (fun x => g x false),avg,← hh]
  ring

omit [NeZero C] in
theorem nine_bits {b : ℕ} (hb : q = 2^b) :
    Nonempty (Nine (ZMod q) ≃ Cube (Fin (9*b))) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp only [Nine,Tri,Cube,Fintype.card_prod,ZMod.card,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,hb,← pow_add]
  congr 1
  omega

variable {J α : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

include m in
theorem simulate_nine (hp : 1/(2*C:ℝ) ≤ σ.p) {b : ℕ} (hb : q = 2^b)
    (hsize : 9*b*(Fintype.card J+1) ≤ Fintype.card α) :
    ∃ (K : Rows (Nine (ZMod q)) J → Law (Example (Cube α)))
      (target : Finset J → Cube α → Bool),
      (Law.uniform _).bind K = Law.uniform _ ∧
      ∀ S, IsJunta (target S) (9*b*(S.card+1)) ∧
        (noisyRows (nineLaw σ) (input9 σ q) S).bind K = labeled (target S) := by
  obtain ⟨φ⟩ := nine_bits hb
  obtain ⟨e⟩ := exists_layout hsize
  obtain ⟨T⟩ := exact_nine_code m hp
  refine ⟨T.padded e φ,rowFn e φ (label H),padded_null _ _ _,fun S => ?_⟩
  exact ⟨row_junta _ _ _ _ (by simp),padded_planted _ _ _ _⟩

end Juntas.LWE
