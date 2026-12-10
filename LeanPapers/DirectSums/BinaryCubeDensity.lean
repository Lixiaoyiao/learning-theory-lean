import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

/-! Edge density of binary traces via downward compression. -/

namespace LeanPapers.DirectSums

open scoped BigOperators FinsetFamily

variable {α : Type*} [DecidableEq α]

private def downPair (A : Finset (Finset α)) (b : α) : Finset (Finset α) :=
  A.nonMemberSubfamily b ∩ A.memberSubfamily b

private theorem mem_downPair {A : Finset (Finset α)} {b : α} {s : Finset α} :
    s ∈ downPair A b ↔ b ∉ s ∧ s ∈ A ∧ insert b s ∈ A := by
  simp only [downPair,Finset.mem_inter,Finset.mem_nonMemberSubfamily,Finset.mem_memberSubfamily]
  tauto

private theorem mem_down_true {a : α} {A : Finset (Finset α)} {s : Finset α} (ha : a ∈ s) :
    s ∈ Down.compression a A ↔ s ∈ A ∧ s.erase a ∈ A := by
  rw [Down.mem_compression,Finset.insert_eq_of_mem ha]
  tauto

private theorem mem_down_false {a : α} {A : Finset (Finset α)} {s : Finset α} (ha : a ∉ s) :
    s ∈ Down.compression a A ↔ s ∈ A ∨ insert a s ∈ A := by
  rw [Down.mem_compression,Finset.erase_eq_of_notMem ha]
  tauto

private theorem downPair_compression_same (A : Finset (Finset α)) (a : α) :
    downPair (Down.compression a A) a = downPair A a := by
  ext s
  by_cases ha : a ∈ s
  · simp [mem_downPair,ha]
  · simp only [mem_downPair,ha,not_false_eq_true,true_and,mem_down_false ha,
      mem_down_true (Finset.mem_insert_self _ _),Finset.erase_insert ha]
    tauto

private theorem downPair_compression_other (A : Finset (Finset α)) {a b : α} (hab : a ≠ b) :
    Down.compression a (downPair A b) ⊆ downPair (Down.compression a A) b := by
  intro s hs
  by_cases ha : a ∈ s
  · obtain ⟨⟨hb,h₀,h₁⟩,⟨_,he₀,he₁⟩⟩ :=
      (and_congr mem_downPair mem_downPair).mp ((mem_down_true ha).mp hs)
    refine mem_downPair.mpr ⟨hb,(mem_down_true ha).mpr ⟨h₀,he₀⟩,?_⟩
    apply (mem_down_true (Finset.mem_insert_of_mem ha)).mpr
    rw [Finset.erase_insert_of_ne hab.symm]
    exact ⟨h₁,he₁⟩
  · have hin : a ∉ insert b s := by simp [hab,ha]
    obtain ⟨hb,h₀,h₁⟩ | ⟨hb,h₀,h₁⟩ :=
      (or_congr mem_downPair mem_downPair).mp ((mem_down_false ha).mp hs)
    · exact mem_downPair.mpr ⟨hb,(mem_down_false ha).mpr (Or.inl h₀),
        (mem_down_false hin).mpr (Or.inl h₁)⟩
    · refine mem_downPair.mpr ⟨fun hb' => hb (Finset.mem_insert_of_mem hb'),
        (mem_down_false ha).mpr (Or.inr h₀),(mem_down_false hin).mpr (Or.inr ?_)⟩
      rwa [Finset.insert_comm]

/-- Number of undirected one-coordinate edges in the Boolean cube induced
by a family of subsets. -/
def cubeEdgeCount [Fintype α] (A : Finset (Finset α)) : ℕ :=
  ∑ b : α, (downPair A b).card

/-- Flip one membership bit in a Boolean-cube vertex. -/
def cubeFlip (s : Finset α) (i : α) : Finset α :=
  if i ∈ s then s.erase i else insert i s

/-- Number of induced cube edges incident to a vertex. -/
def cubeDegree [Fintype α] (A : Finset (Finset α)) (s : Finset α) : ℕ :=
  (Finset.univ.filter (fun i => cubeFlip s i ∈ A)).card

private theorem card_active_eq_twice [Fintype α] (A : Finset (Finset α)) (i : α) :
    (A.filter (fun s => cubeFlip s i ∈ A)).card = 2*(downPair A i).card := by
  let B := downPair A i
  have hB : ∀ s ∈ B, i ∉ s := fun s hs => (mem_downPair.mp hs).1
  have he : A.filter (fun s => cubeFlip s i ∈ A) = B ∪ B.image (insert i) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ⟨hs,hFlip⟩
      unfold cubeFlip at hFlip
      by_cases hi : i ∈ s
      · rw [if_pos hi] at hFlip
        refine Or.inr ⟨s.erase i,mem_downPair.mpr ⟨Finset.notMem_erase _ _,hFlip,?_⟩,
          Finset.insert_erase hi⟩
        rwa [Finset.insert_erase hi]
      · rw [if_neg hi] at hFlip
        exact Or.inl (mem_downPair.mpr ⟨hi,hs,hFlip⟩)
    · rintro (hs | ⟨t,ht,rfl⟩)
      · obtain ⟨hi,ha,hb⟩ := mem_downPair.mp hs
        exact ⟨ha,by simpa only [cubeFlip,if_neg hi] using hb⟩
      · obtain ⟨hi,ha,hb⟩ := mem_downPair.mp ht
        exact ⟨hb,by simpa only [cubeFlip,if_pos (Finset.mem_insert_self _ _),
          Finset.erase_insert hi] using ha⟩
  have hd : Disjoint B (B.image (insert i)) := Finset.disjoint_left.mpr (by
    intro s hs hs'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs'
    exact hB (insert i t) hs (Finset.mem_insert_self _ _))
  have hI : Set.InjOn (insert i) (↑B : Set (Finset α)) := by
    intro u hu v hv hh
    simpa only [Finset.erase_insert (hB _ hu),Finset.erase_insert (hB _ hv)] using
      congrArg (fun s : Finset α => s.erase i) hh
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hI,two_mul]

/-- Every undirected edge contributes one to the degree at each endpoint. -/
theorem sum_cubeDegree_eq_twice_edges [Fintype α] (A : Finset (Finset α)) :
    ∑ s ∈ A, cubeDegree A s = 2*cubeEdgeCount A := by
  have hf (s : Finset α) :
      cubeDegree A s = ∑ i : α, if cubeFlip s i ∈ A then 1 else 0 := by
    rw [cubeDegree,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [hf,cubeEdgeCount]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    (Finset.card_filter (fun s => cubeFlip s i ∈ A) A).symm.trans (card_active_eq_twice A i))

private theorem cubeEdgeCount_compression_le [Fintype α] (A : Finset (Finset α)) (a : α) :
    cubeEdgeCount A ≤ cubeEdgeCount (Down.compression a A) := by
  apply Finset.sum_le_sum
  intro b _
  by_cases hab : a = b
  · subst b
    rw [downPair_compression_same]
  · rw [← Down.card_compression a (downPair A b)]
    exact Finset.card_le_card (downPair_compression_other A hab)

private def rankWeight (A : Finset (Finset α)) : ℕ :=
  ∑ s ∈ A, s.card

private theorem rankWeight_compression_lt {A : Finset (Finset α)} {a : α}
    {s : Finset α} (hs : s ∈ A) (ha : s.erase a ∉ A) :
    rankWeight (Down.compression a A) < rankWeight A := by
  let move (t : Finset α) := if t.erase a ∈ A then t else t.erase a
  have hMap : A.image move = Down.compression a A := by
    apply Finset.eq_of_subset_of_card_le
    · rintro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      unfold move
      split
      · rename_i h
        exact Down.mem_compression.mpr (Or.inl ⟨hu,h⟩)
      · exact Down.erase_mem_compression hu
    · rw [Down.card_compression]
      apply Finset.card_le_card_of_injOn move
      · exact fun u hu => Finset.mem_image_of_mem _ hu
      · intro u hu v hv he
        change u ∈ A at hu
        change v ∈ A at hv
        unfold move at he
        split at he <;> split at he
        · exact he
        · rename_i hv'
          exact False.elim (hv' (he ▸ hu))
        · rename_i hu' _
          exact False.elim (hu' (he.symm ▸ hv))
        · rename_i hu' hv'
          have hua : a ∈ u := by
            by_contra h
            exact hu' (by rwa [Finset.erase_eq_of_notMem h])
          have hva : a ∈ v := by
            by_contra h
            exact hv' (by rwa [Finset.erase_eq_of_notMem h])
          simpa only [Finset.insert_erase hua,Finset.insert_erase hva] using congrArg (insert a) he
  unfold rankWeight
  rw [← hMap,Finset.sum_image]
  · apply Finset.sum_lt_sum
    · intro t _
      unfold move
      split
      · exact le_rfl
      · exact Finset.card_le_card (Finset.erase_subset _ _)
    · refine ⟨s,hs,?_⟩
      have h : a ∈ s := by
        by_contra hn
        exact ha (by rwa [Finset.erase_eq_of_notMem hn])
      rw [show move s = s.erase a from if_neg ha]
      exact Finset.card_erase_lt_of_mem h
  · exact Finset.injOn_of_card_image_eq (by rw [hMap,Down.card_compression])

private theorem exists_downward_closed [Fintype α] (A : Finset (Finset α)) :
    ∃ B : Finset (Finset α), B.card = A.card ∧ B.vcDim ≤ A.vcDim ∧
      cubeEdgeCount A ≤ cubeEdgeCount B ∧ (∀ s ∈ B, ∀ t ⊆ s, t ∈ B) := by
  classical
  induction h : rankWeight A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hC : ∀ s ∈ A, ∀ a : α, s.erase a ∈ A
    · refine ⟨A,rfl,le_rfl,le_rfl,fun s hs t ht => ?_⟩
      have hDel : ∀ L : Finset α, s \ L ∈ A := by
        intro L
        induction L using Finset.induction with
        | empty => simpa using hs
        | @insert b L hb ihL =>
          rw [Finset.sdiff_insert]
          exact hC _ ihL b
      simpa only [Finset.sdiff_sdiff_eq_self ht] using hDel (s \ t)
    · push Not at hC
      obtain ⟨s,hs,a,ha⟩ := hC
      let C := Down.compression a A
      have hlt : rankWeight C < n := h ▸ rankWeight_compression_lt hs ha
      obtain ⟨B,hB,hVC,hEdge,hDown⟩ := ih (rankWeight C) hlt C rfl
      exact ⟨B,hB.trans (Down.card_compression a A),
        hVC.trans (Finset.vcDim_compress_le a A),
        (cubeEdgeCount_compression_le A a).trans hEdge,hDown⟩

private theorem cubeEdgeCount_eq_rankWeight [Fintype α] {A : Finset (Finset α)}
    (hA : ∀ s ∈ A, ∀ t ⊆ s, t ∈ A) : cubeEdgeCount A = rankWeight A := by
  have he (b : α) : downPair A b = A.memberSubfamily b := by
    ext s
    simp only [mem_downPair,Finset.mem_memberSubfamily]
    exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h =>
      ⟨h.2,hA _ h.1 _ (Finset.subset_insert _ _),h.1⟩⟩
  have hCard (b : α) :
      (downPair A b).card = ∑ s ∈ A, if b ∈ s then 1 else 0 := by
    rw [he,Finset.memberSubfamily,Finset.card_image_of_injOn]
    · exact Finset.card_filter (fun s => b ∈ s) A
    · exact (Finset.erase_injOn' _).mono (by simp)
  simp only [cubeEdgeCount,hCard]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.card_filter]
  simp

private def rankLayer (A : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  A.filter (fun s => s.card = k)

private theorem rankLayer_local_LYM [Fintype α] {A : Finset (Finset α)}
    (hA : ∀ s ∈ A, ∀ t ⊆ s, t ∈ A) (k : ℕ) :
    (rankLayer A (k+1)).card * (k+1) ≤
      (rankLayer A k).card * (Fintype.card α - (k+1) + 1) := by
  have hSize : (↑(rankLayer A (k+1)) : Set (Finset α)).Sized (k+1) :=
    fun _ hs => (Finset.mem_filter.mp hs).2
  apply (Finset.card_mul_le_card_shadow_mul hSize).trans
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro t ht
  obtain ⟨s,hs,a,ha,rfl⟩ := Finset.mem_shadow_iff.mp ht
  obtain ⟨hsA,hsC⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hA s hsA _ (Finset.erase_subset _ _),
    Nat.add_right_cancel ((Finset.card_erase_add_one ha).trans hsC)⟩

private theorem rankWeight_fin8_le {A : Finset (Finset (Fin 8))}
    (hne : A.Nonempty) (hA : ∀ s ∈ A, ∀ t ⊆ s, t ∈ A) (hVC : A.vcDim ≤ 3) :
    93 * (2 * rankWeight A) ≤ 464 * A.card := by
  have hRank (s : Finset (Fin 8)) (hs : s ∈ A) : s.card ≤ 3 := by
    have hshatter : A.Shatters s := fun t ht => ⟨t,hA s hs t ht,Finset.inter_eq_right.mpr ht⟩
    exact hshatter.card_le_vcDim.trans hVC
  have hm : ∀ s ∈ A, s.card ∈ Finset.range 4 :=
    fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (hRank s hs))
  have hC : A.card = ∑ k ∈ Finset.range 4, (rankLayer A k).card := by
    calc
      _ = ∑ _ ∈ A, (1 : ℕ) := Finset.card_eq_sum_ones A
      _ = ∑ k ∈ Finset.range 4, ∑ _ ∈ rankLayer A k, (1 : ℕ) :=
        (Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))).symm
      _ = _ := Finset.sum_congr rfl (fun k _ => (Finset.card_eq_sum_ones (rankLayer A k)).symm)
  have hW : rankWeight A = ∑ k ∈ Finset.range 4, (rankLayer A k).card * k := by
    unfold rankWeight
    rw [← Finset.sum_fiberwise_of_maps_to hm (fun s => s.card)]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ s ∈ rankLayer A k, s.card) = _
    trans ∑ _ ∈ rankLayer A k, k
    · exact Finset.sum_congr rfl (fun s hs => (Finset.mem_filter.mp hs).2)
    · simp
  have h₀ : (rankLayer A 0).card = 1 := by
    obtain ⟨s,hs⟩ := hne
    have he : ∅ ∈ A := hA s hs ∅ (Finset.empty_subset _)
    have hz : rankLayer A 0 = {∅} := by
      ext t
      simp only [rankLayer,Finset.mem_filter,Finset.card_eq_zero,Finset.mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ he,h⟩⟩
    simp [hz]
  have h₁ : (rankLayer A 1).card ≤ 8 := by
    have he : rankLayer A 1 ⊆ (Finset.univ : Finset (Fin 8)).powersetCard 1 := by
      intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hs).2⟩
    simpa [Finset.card_powersetCard] using Finset.card_le_card he
  have h₂ := rankLayer_local_LYM hA 1
  have h₃ := rankLayer_local_LYM hA 2
  norm_num at h₂ h₃
  rw [hC,hW]
  norm_num [Finset.sum_range_succ, h₀]
  omega

/-- The mean degree of an induced subgraph of the eight-dimensional
binary cube of VC dimension at most three is at most \(464/93\). -/
theorem binary_cube_edge_density_bound {A : Finset (Finset (Fin 8))}
    (hne : A.Nonempty) (hVC : A.vcDim ≤ 3) :
    93 * (2 * cubeEdgeCount A) ≤ 464 * A.card := by
  obtain ⟨B,hCard,hBVC,hEdge,hDown⟩ := exists_downward_closed A
  have hB : B.Nonempty := Finset.card_pos.mp (hCard.symm ▸ Finset.card_pos.mpr hne)
  calc
    _ ≤ 93 * (2 * cubeEdgeCount B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hEdge)
    _ = 93 * (2 * rankWeight B) := by rw [cubeEdgeCount_eq_rankWeight hDown]
    _ ≤ 464 * B.card := rankWeight_fin8_le hB hDown (hBVC.trans hVC)
    _ = _ := by rw [hCard]

/-- A nonempty family of eight-bit strings of VC dimension at most
three has strictly fewer than five incident edges per vertex on average. -/
theorem binary_cube_edge_density_lt_five {A : Finset (Finset (Fin 8))}
    (hne : A.Nonempty) (hVC : A.vcDim ≤ 3) : 2 * cubeEdgeCount A < 5 * A.card := by
  have h := binary_cube_edge_density_bound hne hVC
  have hCard := Finset.card_pos.mpr hne
  omega

end LeanPapers.DirectSums
