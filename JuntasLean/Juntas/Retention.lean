import Juntas.FairVotes
import Juntas.Degree
import Juntas.Short

/-! Conditioning on short blocks, and the residual polynomial. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Family ι}
    {i : ι} {r a d : ℕ}

def residual (F : Family ι) (K : ℕ) := F \ shortBlocks F K

omit [Fintype ι] in
theorem residual_count (h : Valid F) (hr : (positions F).card ≤ r)
    (ha : 1 ≤ a) : (residual F (r/a)).card ≤ a-1 := by
  let G := residual F (r/a)
  have hg : G ⊆ F := sdiff_subset
  have hb : G.card * (r/a + 1) ≤ r := by
    calc
      _ = ∑ _B ∈ G, (r/a + 1) := by simp
      _ ≤ ∑ B ∈ G, B.card := by
        apply sum_le_sum
        intro B hB
        have hn := (mem_sdiff.mp hB).2
        exact Nat.lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hg hB,he⟩))
      _ = (positions G).card := (h.sub hg).size.symm
      _ ≤ r := (card_le_card (positions_mono hg)).trans hr
  have hu : r < a * (r/a + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have : G.card < a := Nat.lt_of_mul_lt_mul_right (hb.trans_lt hu)
  exact Nat.le_sub_one_of_lt this

omit [Fintype ι] in
theorem Valid.separate (h : Valid F) (hg : G ⊆ F)
    (hi : i ∈ positions G) : i ∉ positions (F \ G) := by
  intro hi'
  obtain ⟨A,ha,hA⟩ := mem_positions.mp hi
  obtain ⟨B,hb,hB⟩ := mem_positions.mp hi'
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
  exact hn ((h.2 _ (hg ha) _ hb i hA hB) ▸ ha)

def retain (G : Family ι) (x : Cube ι) := countVotes G x = G.card/2

theorem retained_label (hg : G ⊆ F) (ho : F.card % 2 = 1) {x : Cube ι} (hx : retain G x) :
    threshold F x = threshold (F \ G) x := by
  have hc : countVotes F x = countVotes (F \ G) x + countVotes G x := by
    have hh : voters G x ⊆ voters F x := filter_subset_filter _ hg
    have he : voters (F \ G) x = voters F x \ voters G x := by
      ext A
      simp only [voters,mem_filter,mem_sdiff]
      tauto
    rw [countVotes,countVotes,countVotes,he,card_sdiff_of_subset hh,Nat.sub_add_cancel
      (card_le_card hh)]
  have hh := card_le_card hg
  apply Bool.eq_iff_iff.mpr
  unfold retain at hx
  simp only [threshold,decide_eq_true_eq,card_sdiff_of_subset hg,hc,hx]
  omega

def blank (S : Finset ι) (x : Cube ι) : Cube ι := fun i => if i ∈ S then false else x i

omit [Fintype ι] in
theorem blank_flip {S : Finset ι} (hi : i ∈ S) (x : Cube ι) :
    blank S (flipBit i x) = blank S x := by
  funext j
  by_cases hj : j = i
  · subst j; simp [blank,hi]
  simp [blank,flipBit_other hj]

omit [Fintype ι] in
theorem blank_other {S : Finset ι} (hi : i ∉ S) (x : Cube ι) :
    blank S (flipBit i x) = flipBit i (blank S x) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [blank,hi]
  simp [flipBit_other hj,blank]

omit [Fintype ι] in
theorem Degree.blank_input {f : BoolFn ι} (h : Degree d f) (S : Finset ι) :
    Degree d (f ∘ blank S) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at h ⊢
    exact fun _ _ => h _ _
  | succ d ih =>
    rw [Degree] at h ⊢
    intro i
    by_cases hi : i ∈ S
    · rw [show diff i (f ∘ blank S) = fun _ => false by funext x; simp [diff,blank_flip hi]]
      exact degree_const _ _
    rw [show diff i (f ∘ blank S) = diff i f ∘ blank S by funext x; simp [diff,blank_other hi]]
    exact ih (h i)

theorem blank_residual (h : Valid F) (hg : G ⊆ F) :
    threshold (F \ G) ∘ blank (positions G) = threshold (F \ G) := by
  funext x
  apply threshold_depends
  intro i hi
  have hh : i ∉ positions G := fun hx => h.separate hg hx hi
  simp [blank,hh]

theorem retain_mass (hg : Valid G) (P : Cube ι → Prop)
    (hp : ∀ i ∈ positions G, ∀ x, P (flipBit i x) ↔ P x) :
    mass (fun x => retain G x ∧ P x) = fairCount G.card (G.card/2) * mass P := by
  have he := fair_votes hg (G.card/2) (fun x => if P x then 1 else 0)
    (fun i hi x => by simp [hp i hi x])
  refine Eq.trans ?_ he
  apply congrArg avg
  funext x
  by_cases h : retain G x <;> by_cases h' : P x <;> simp [retain] at h <;> simp [retain,h,h']

theorem reject_probability (h : Valid F) (hg : G ⊆ F) (hr : G.card ≤ r)
    (ho : F.card % 2 = 1) (hd : (F \ G).card ≤ d)
    {f : BoolFn ι} (hf : Degree d f) (hn : f ∘ blank (positions G) ≠ threshold (F \ G)) :
    1/(((r:ℝ)+1)*2^d) ≤ mass (fun x => retain G x ∧
      (f ∘ blank (positions G)) x ≠ threshold F x) := by
  let T := threshold (F \ G)
  let Q := f ∘ blank (positions G)
  let P := fun x => (Q x ^^ T x) = true
  have hs : ∃ x, P x := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    change Q x ≠ T x at hx
    exact ⟨x,by simpa [P] using hx⟩
  have hp (i) (hi : i ∈ positions G) (x : Cube ι) : P (flipBit i x) ↔ P x := by
    have hu : T (flipBit i x) = T x := by
      unfold T threshold
      rw [count_flip (h.separate hg hi)]
    simp [P,Q,blank_flip hi,hu]
  have hm : 1/(2:ℝ)^d ≤ mass P :=
    ((hf.blank_input _).add (degree_threshold (h.sub sdiff_subset) hd)).minimum hs
  have hl : 1/((r:ℝ)+1) ≤ fairCount G.card (G.card/2) := by
    apply le_trans _ (fairCount_middle _)
    gcongr
  rw [show 1/(((r:ℝ)+1)*2^d) = (1/((r:ℝ)+1)) * (1/2^d) by rw [div_mul_div_comm,one_mul]]
  refine le_trans (mul_le_mul hl hm (by positivity) (by unfold fairCount; positivity)) ?_
  rw [← retain_mass (h.sub hg) P hp]
  apply mass_mono
  rintro x ⟨hx,hh⟩
  rw [retained_label hg ho hx]
  exact ⟨hx,by simpa [P,Q,T] using hh⟩

end Juntas
