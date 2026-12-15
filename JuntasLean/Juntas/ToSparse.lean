import Juntas.Table
import Juntas.ValidateSharp
import Juntas.SparseSecret

/-! Uniform junta prediction implies sparse testing. This includes
all source rows spent on both training and the 400 held-out trials. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian

variable {B C H q b L k r m : ℕ} [NeZero C] [NeZero q] {J α Ω X : Type}
    [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    [Fintype Ω] [Fintype X] {V : ℝ} (hv : 0 < V)

theorem sparse_stability {μ ν : Law (ZMod q)} {ε : ℝ}
    (h : Close ε μ ν) (S : Finset J) :
    Close ((S.card+1:ℕ)*ε) (sparse μ S) (sparse ν S) := by
  rw [sparse,sparse,lump_eq,lump_eq]
  exact (lump_stable h S.card).bind _

def costRows (m : ℕ) := (m+400)*9
def chop (m : ℕ) : Fin (m+400) × Fin 9 ≃ Fin (costRows m) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [costRows])

def lawError (V : ℝ) (L N : ℕ) := cutLoss V L + (2*L+1:ℕ)/(N:ℝ)

def inputLoss (m k L N : ℕ) (V : ℝ) :=
  ((m+400:ℕ):ℝ) * (9 * ((k+1:ℕ) * lawError V L N))

variable (M : Moduli B C H q)
    (ν : Law Ω) (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)

include M in
theorem learner_test {N : ℕ} (hV : 1 ≤ V) (hN : 0 < N)
    (hb : q = 2^b) (hsize : 9*b*(Fintype.card J+1) ≤ Fintype.card α)
    (hB : 2*halfRange L k ≤ B) (hr : 9*b*(k+1) ≤ r)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3-1/20 ≤ success ν eval A (labeled f) (1/4)) :
    ∃ D : (Fin (costRows m) → Response J q) → ℝ,
      Test D ∧ ∀ S : Finset J, S.card = k →
      3/5 - inputLoss m k L N V ≤ ((sparse (wrap hv q) S).iid (costRows m)).mean D -
        ((Law.uniform _).iid (costRows m)).mean D := by
  obtain ⟨μ,_,hc⟩ := grid_gauss hv hV L N hN
  obtain ⟨K,F,h₀,h₁⟩ := finite_simulator M μ hb hsize hB
  rw [Law.mass_iid_uniform] at h₀
  let D := sourceTest ν eval A K 400
  refine ⟨D ∘ Law.cut (chop m),fun x => source_test ν eval A K 400 _,?_⟩
  intro S hS
  obtain ⟨hj,he⟩ := h₁ S hS
  have hJ : IsJunta (F S) r := by
    obtain ⟨T,ht,hd⟩ := hj
    exact ⟨T,ht.trans hr,hd⟩
  have hh := sparse_stability (hc q) S
  rw [hS] at hh
  have ht := (hh.iid 9).bind K
  rw [he] at ht
  have hx := after_simulation ν eval A K h₀ _ _ ht (hs _ hJ)
  have hp (μ₀ : Law (Response J q)) : ((μ₀.iid 9).iid (m+400)).mean D =
      (μ₀.iid (costRows m)).mean (D ∘ Law.cut (chop m)) := by
    have hu := congrArg (fun p => Law.mean p D) (Law.iid_cut μ₀ (chop m))
    dsimp only at hu
    rw [Law.mean_map] at hu
    exact hu.symm
  rw [← hp,← hp,Law.mass_iid_uniform (α := Response J q) 9]
  simpa only [Nat.cast_ofNat] using hx

include M in
theorem learner_advantage [Nonempty (Weight J k)] {N : ℕ} (hV : 1 ≤ V) (hN : 0 < N)
    (hb : q = 2^b) (hsize : 9*b*(Fintype.card J+1) ≤ Fintype.card α)
    (hB : 2*halfRange L k ≤ B) (hr : 9*b*(k+1) ≤ r)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3-1/20 ≤ success ν eval A (labeled f) (1/4))
    (hcost : inputLoss m k L N V ≤ 1/10) :
    ∃ D : (Fin (costRows m) → Response J q) → ℝ, Test D ∧ 1/2 ≤ sparseAdv hv k D := by
  obtain ⟨D,hd,hgap⟩ := learner_test hv M ν eval A hV hN hb hsize hB hr hs
  refine ⟨D,hd,?_⟩
  unfold sparseAdv
  rw [le_sub_iff_add_le]
  refine le_trans (le_of_eq ((Law.uniform (Weight J k)).mean_const _).symm) ?_
  apply Law.mean_mono
  intro S
  have he := hgap S.val (mem_powersetCard.mp S.property).2
  linarith only [he,hcost]

end Juntas.LWE
