import DT.Entropy

/-! Mutual information is unchanged by renaming an answer inside a
posterior. This lets the graph hypothesis use a fixed alphabet of H+1
labels, regardless of the much larger alphabet of a local codeword. -/
namespace DT.Info
open Finset

variable {A B C D E : Type} [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
variable (s : Finset A) (f : A → B) (g : A → C)

theorem drop_nonneg [DecidableEq A] (hn : s.Nonempty) : 0 ≤ drop s f g := by
  have h := missing_pairs s f g ∅ (empty_subset _) (by simp)
  rw [card_empty,Nat.cast_zero] at h
  exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr (card_pos.mpr hn))

theorem drop_symm : drop s f g = drop s g f := by
  rw [drop_sum,drop_sum]
  apply sum_congr rfl
  intro i _
  have h : freq s (fun j => (f j,g j)) i = freq s (fun j => (g j,f j)) i := by
    unfold freq fibre
    congr 2
    ext j
    simp [and_comm]
  rw [h]
  ring

theorem entropy_const (b : B) : entropy s (fun _ => b) = 0 := by
  simp [entropy,surprise,freq,fibre]

theorem drop_const (b : B) : drop s (fun _ => b) g = 0 := by
  simp [drop,entropy_const]

def SameFibres (f' : A → D) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b

theorem freq_eq (f' : A → D) (h : SameFibres s f f') {a} (ha : a ∈ s) :
    freq s f a = freq s f' a := by
  unfold freq fibre
  rw [filter_congr (s := s) (fun b hb => h b hb a ha)]

theorem rename (f' : A → D) (g' : A → E)
    (hf : SameFibres s f f') (hg : SameFibres s g g') :
    drop s f g = drop s f' g' := by
  have both : SameFibres s (fun i => (f i,g i)) (fun i => (f' i,g' i)) := by
    intro i hi j hj
    simp [hf i hi j hj,hg i hi j hj]
  rw [drop_sum,drop_sum]
  apply sum_congr rfl
  intro a ha
  rw [freq_eq s f f' hf ha, freq_eq s g g' hg ha, freq_eq s _ _ both ha]

theorem code {H : ℕ} (h : (s.image f).card ≤ H) :
    ∃ f' : A → Fin (H+1), SameFibres s f f' := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥(s.image f)) ≤ Fintype.card (Fin (H+1)) by
      rw [Fintype.card_coe,Fintype.card_fin]; omega)
  let e := fun i => if hi : f i ∈ s.image f then j ⟨f i,hi⟩ else 0
  refine ⟨e,fun i hi k hk => ?_⟩
  unfold e
  rw [dif_pos (mem_image_of_mem f hi),dif_pos (mem_image_of_mem f hk)]
  exact ⟨fun h' => congrArg j (Subtype.ext h'),fun h' => congrArg Subtype.val (j.injective h')⟩

end DT.Info
