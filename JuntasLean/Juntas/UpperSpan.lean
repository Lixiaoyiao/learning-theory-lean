import Juntas.PublicUpper

noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Decoding
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] (c : Codec K)
    {u k : ℕ} {δ τ : ℝ}

def jointFailure (c : Codec K) (hk : 32 ≤ k) {u m : ℕ}
    [Nonempty (Weight (SupportIndex u) m)] (t : ℕ) (S : Weight (SupportIndex u) k) :=
  (values c hk).mean fun H => ((Law.uniform (Weight (SupportIndex u) m)).iid t).mean
    (fun U => (Law.uniform (Public K u k)).prob (jointError S H U))

theorem span_upper (h : SizeOK (Fintype.card K) τ u k) (hd : Critical (Fintype.card K) δ)
    (hw : Window δ k) (hm : 8 ≤ width k) :
    AvailableDecoder c h.high u (threshold (Fintype.card K) τ u k)
      (spanBudget (Fintype.card K) τ δ u k) (spanError (Fintype.card K) δ u k) ∧
    ∃ hs : Nonempty (Weight (SupportIndex u) (trialSize (Fintype.card K) τ u k)),
      ∀ S, @jointFailure K _ _ _ k c h.high u _ hs (trialCount δ u k) S ≤
        spanError (Fintype.card K) δ u k := by
  let q := Fintype.card K
  let m := trialSize q τ u k
  let t := trialCount δ u k
  let g := threshold q τ u k
  let Ω := Draws (SupportIndex u) m t
  letI : Nonempty (SupportIndex u) := ⟨⟨0,population_pos _⟩⟩
  letI hs : Nonempty (Weight (SupportIndex u) m) :=
    weight_inhabited (by rw [Fintype.card_fin]; exact h.geometry.2.2.2.1)
  have hg : m+g ≤ Fintype.card (Tests u k) := by
    rw [Fintype.card_fin]; exact h.geometry.2.2.1
  have hw' : weightAt δ k ≤ m := (h.trial_space hw.weight_range.2.le).1
  have he (S : Weight (SupportIndex u) k) : jointFailure (m := m) c h.high t S ≤
      spanError q δ u k := by
    have hh := (deletion_upper (D := Tests u k) (values c h.high) S (trial_pos δ u k) hw' hg).2
    simp only [Fintype.card_fin] at hh
    refine hh.trans (le_trans (add_le_add ?_ le_rfl) (h.span_small hw hm))
    refine le_trans ?_ (lemma_27 c hd hw)
    exact Law.prob_mono _ (fun _ hx hh => hx hh.2)
  refine ⟨⟨Ω,inferInstance,(Law.uniform (Weight (SupportIndex u) m)).iid t,
    fun A U => collect (K := K) A U,?_,?_⟩,hs,he⟩
  · intro A U
    have hh := question_budget (K := K) (L := Labels k) A U
      (g := g) (by rw [Module.finrank_pi]; exact hg)
    simp only [Fintype.card_fin] at hh
    exact hh
  intro S
  refine le_trans ?_ (he S)
  apply Law.mean_mono
  intro H
  apply Law.mean_mono
  intro U
  exact Law.prob_mono _ fun _ h => Or.inl h

end Juntas.Decoding
