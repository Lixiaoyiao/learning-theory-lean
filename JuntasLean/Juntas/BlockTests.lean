import Juntas.FairVotes

/-! Identification of the unknown blocks using relevance and two flips. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family ι}
  {B C : Finset ι} {i j : ι}

omit [Fintype ι] in
theorem Valid.isolated (h : Valid F) (hB : B ∈ F) (hi : i ∈ B) :
    i ∉ positions (F.erase B) := by
  intro hh
  obtain ⟨A,hA,hiA⟩ := mem_positions.mp hh
  obtain ⟨hn,ha⟩ := mem_erase.mp hA
  exact hn (h.2 _ ha _ hB _ hiA hi)

theorem pivotal (h : Valid F) (hB : B ∈ F) (hi : i ∈ B) :
    Relevant (threshold F) i := by
  have hs := card_erase_of_mem hB
  have hp : 0 < F.card := card_pos.mpr ⟨B,hB⟩
  obtain ⟨x,hx⟩ := vote_exists (h.sub (erase_subset B _)) (show F.card/2 ≤ (F.erase B).card by omega)
  have he (y : Cube ι) : countVotes F y =
      countVotes (F.erase B) y + if vote B y then 1 else 0 := by
    simpa only [insert_erase hB] using count_insert (notMem_erase B F) y
  apply relevant_iff.mpr
  refine ⟨x,?_⟩
  rw [threshold,threshold,he,he (flipBit i x),count_flip (h.isolated hB hi),hx,vote_flip hi]
  cases vote B x <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
    if_false] <;> simp <;> omega

theorem threshold_support (h : Valid F) : actualSupport (threshold F) = positions F := by
  apply Subset.antisymm (actualSupport_min (threshold_depends F))
  intro i hi
  obtain ⟨B,hB,hiB⟩ := mem_positions.mp hi
  exact mem_filter.mpr ⟨mem_univ _,pivotal h hB hiB⟩

def Together (f : Cube ι → Bool) (i j : ι) : Prop :=
  ∀ x, f (flipBit i (flipBit j x)) = f x

theorem same_block (h : Valid F) (hB : B ∈ F) (hi : i ∈ B) (hj : j ∈ B) :
    Together (threshold F) i j := by
  intro x
  have he : voters F (flipBit i (flipBit j x)) = voters F x := by
    apply voters_eq
    intro A hA
    by_cases he : A = B
    · subst A; rw [vote_flip hi,vote_flip hj,Bool.not_not]
    rw [vote_unchanged (show i ∉ A from fun ha => he (h.2 A hA B hB _ ha hi)),
      vote_unchanged (show j ∉ A from fun ha => he (h.2 A hA B hB _ ha hj))]
  simp [threshold,countVotes,he]

def clearBlock (B : Finset ι) (i : ι) (x : Cube ι) :=
  if vote B x then flipBit i x else x

theorem clear_false (hi : i ∈ B) (x : Cube ι) : vote B (clearBlock B i x) = false := by
  unfold clearBlock
  split <;> simp_all [vote_flip hi]

theorem clear_other (hi : i ∉ C) (B : Finset ι) (x : Cube ι) :
    vote C (clearBlock B i x) = vote C x := by
  unfold clearBlock
  split
  · exact vote_unchanged hi _
  rfl

theorem clear_outside (hi : i ∉ positions F) (B : Finset ι) (x : Cube ι) :
    countVotes F (clearBlock B i x) = countVotes F x := by
  unfold clearBlock
  split
  · exact count_flip hi _
  rfl

theorem different_blocks (h : Valid F) (hB : B ∈ F) (hC : C ∈ F)
    (hn : B ≠ C) (hi : i ∈ B) (hj : j ∈ C) :
    ¬Together (threshold F) i j := by
  let G := (F.erase B).erase C
  have hc := mem_erase.mpr ⟨Ne.symm hn,hC⟩
  have hs : G ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
  have hg : G.card = F.card - 2 := by
    simp only [G,card_erase_of_mem hc,card_erase_of_mem hB,Nat.sub_sub]
  have hp : 2 ≤ F.card := by
    have hh := card_pos.mpr (show (F.erase B).Nonempty from ⟨_,hc⟩)
    rw [card_erase_of_mem hB] at hh
    omega
  have hi' : i ∉ positions G := fun hh => h.isolated hB hi
    (positions_mono (erase_subset _ _) hh)
  have hj' : j ∉ positions G := (h.sub (erase_subset B F)).isolated hc hj
  have he (x : Cube ι) : countVotes F x = countVotes G x +
      (if vote C x then 1 else 0) + if vote B x then 1 else 0 := by
    have hh := count_insert (notMem_erase C (F.erase B)) x
    rw [insert_erase hc] at hh
    simpa only [insert_erase hB,hh,G] using count_insert (notMem_erase B F) x
  obtain ⟨x,hx⟩ := vote_exists (h.sub hs) (show F.card/2-1 ≤ G.card by omega)
  have hic : i ∉ C := fun h' => hn (h.2 _ hB _ hC _ hi h')
  have hjb : j ∉ B := fun h' => hn (h.2 _ hB _ hC _ h' hj)
  let y := clearBlock B i (clearBlock C j x)
  have hy : countVotes G y = F.card/2-1 := by
    unfold y
    rw [clear_outside hi',clear_outside hj',hx]
  have hyb : vote B y = false := clear_false hi _
  have hyc : vote C y = false := (clear_other hic B _).trans (clear_false hj _)
  intro ht
  have hr := ht y
  rw [threshold,threshold,he,he y,count_flip hi',count_flip hj',hy,
    vote_unchanged hic,vote_flip hj,vote_flip hi,vote_unchanged hjb,hyb,hyc] at hr
  simp at hr
  omega

def recoverFamily (f : Cube ι → Bool) : Family ι :=
  (actualSupport f).image fun i => (actualSupport f).filter (Together f i)

theorem recoverFamily_exact (h : Valid F) : recoverFamily (threshold F) = F := by
  rw [recoverFamily,threshold_support h]
  have he (i) (B) (hB : B ∈ F) (hi : i ∈ B) :
      (positions F).filter (Together (threshold F) i) = B := by
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨hj,ht⟩
      obtain ⟨C,hC,hj'⟩ := mem_positions.mp hj
      by_cases h' : B = C
      · exact h'.symm ▸ hj'
      exact (different_blocks h hB hC h' hi hj' ht).elim
    exact fun hj => ⟨mem_positions.mpr ⟨B,hB,hj⟩,same_block h hB hi hj⟩
  ext A
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨B,hB,hiB⟩ := mem_positions.mp hi
    rw [he _ _ hB hiB]
    exact hB
  intro ha
  obtain ⟨i,hi⟩ := h.1 _ ha
  exact ⟨i,mem_positions.mpr ⟨_,ha,hi⟩,he _ _ ha hi⟩

end Juntas
