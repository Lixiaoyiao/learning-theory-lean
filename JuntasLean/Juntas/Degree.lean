import Juntas.Blocks
import Juntas.Experiments

/-! Boolean degree by iterated differences. In particular the distance
bound is proved without counting polynomial representations. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [DecidableEq ι]

abbrev BoolFn (ι : Type) := Cube ι → Bool
def diff (i : ι) (f : BoolFn ι) : BoolFn ι := fun x => f x ^^ f (flipBit i x)
def Degree : ℕ → BoolFn ι → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (diff i f)

variable {f g : BoolFn ι} {d : ℕ}

theorem degree_const (d : ℕ) (b : Bool) : Degree d (fun _ : Cube ι => b) := by
  induction d generalizing b with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    rw [Degree]
    intro i
    rw [show diff i (fun _ : Cube ι => b) = fun _ => false by funext x; simp [diff]]
    exact ih false

theorem Degree.up (h : Degree d f) : Degree (d+1) f := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at h
    rw [Degree]
    intro i
    rw [Degree]
    intro x y
    simp only [diff,h x y,h (flipBit i x) (flipBit i y)]
  | succ d ih =>
    rw [Degree] at h ⊢
    exact fun i => ih (h i)

theorem Degree.mono {e : ℕ} (h : Degree d f) (he : d ≤ e) : Degree e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.up

theorem Degree.add (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun x => f x ^^ g x) := by
  induction d generalizing f g with
  | zero =>
    rw [Degree] at *
    intro x y
    rw [hf x y,hg x y]
  | succ d ih =>
    rw [Degree] at hf hg ⊢
    intro i
    have h : diff i (fun x => f x ^^ g x) = fun x => diff i f x ^^ diff i g x := by
      funext x
      simp only [diff]
      cases f x <;> cases g x <;> cases f (flipBit i x) <;> cases g (flipBit i x) <;> rfl
    rw [h]
    exact ih (hf i) (hg i)

theorem Degree.flip (hf : Degree d f) (i : ι) :
    Degree d (fun x => f (flipBit i x)) := by
  induction d generalizing f with
  | zero =>
    rw [Degree] at hf ⊢
    exact fun _ _ => hf _ _
  | succ d ih =>
    rw [Degree] at hf ⊢
    intro j
    have hc (x : Cube ι) : flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
      simp only [flipBit,shift_assoc,shift_comm (unitBit j) (unitBit i)]
    simp only [show diff j (fun x => f (flipBit i x)) = fun x => diff j f (flipBit i x) by
      funext x; simp [diff,hc]]
    exact ih (hf j)

variable [Fintype ι]
theorem constant_of_flips (h : ∀ i x, f (flipBit i x) = f x) (x y : Cube ι) : f x = f y := by
  apply depends_actualSupport f
  intro i hi
  obtain ⟨z,hz⟩ := relevant_iff.mp (mem_filter.mp hi).2
  exact (hz (h i z).symm).elim

theorem wt_flip_le (i : ι) (x : Cube ι) : wt (flipBit i x) ≤ wt x + 1 := by
  have he : supp (unitBit i) = {i} := by ext j; simp [unitBit]
  simpa only [wt,he,card_singleton] using wt_shift x (unitBit i)

theorem Degree.determined (hf : Degree d f) (hg : Degree d g)
    (h : ∀ x, wt x ≤ d → f x = g x) : f = g := by
  induction d generalizing f g with
  | zero =>
    rw [Degree] at hf hg
    funext x
    rw [hf x (zeros _),hg x (zeros _),h _ (by simp)]
  | succ d ih =>
    rw [Degree] at hf hg
    have he (i : ι) : diff i f = diff i g := by
      apply ih (hf i) (hg i)
      intro x hx
      rw [diff,diff,h x (by omega),h _ ((wt_flip_le i x).trans (by omega))]
    have hh (i : ι) (x : Cube ι) : (f (flipBit i x) ^^ g (flipBit i x)) = (f x ^^ g x) := by
      have hc := congrFun (he i) x
      simp only [diff] at hc
      cases hf' : f x <;> cases hg' : g x <;> cases hf'' : f (flipBit i x) <;>
        cases hg'' : g (flipBit i x) <;> simp_all only [Bool.xor_false,
          Bool.xor_true,Bool.not_true,Bool.not_false,Bool.false_eq_true,
          Bool.true_eq_false]
    funext x
    have hy := constant_of_flips (f := fun z => f z ^^ g z) hh x (zeros _)
    simpa [h (zeros _) (by simp)] using hy

theorem diff_mass (i : ι) (f : BoolFn ι) :
    mass (fun x => diff i f x = true) ≤ 2 * mass (fun x => f x = true) := by
  let μ := Law.uniform (Cube ι)
  have he : μ.prob (fun x => f (flipBit i x) = true) = μ.prob (fun x => f x = true) := by
    rw [Law.prob_uniform,Law.prob_uniform]
    exact avg_equiv (shift_involutive (unitBit i)).toPerm _ _ (fun _ => rfl)
  rw [two_mul,← Law.prob_uniform,← Law.prob_uniform]
  change μ.prob _ ≤ μ.prob _ + μ.prob _
  conv_rhs => rhs; rw [← he]
  refine le_trans (μ.prob_mono ?_) (μ.prob_or _ _)
  intro x hx
  unfold diff at hx
  cases h : f x <;> cases h' : f (flipBit i x) <;> simp_all

/-- Minimum relative distance for a binary polynomial of degree ≤ d. -/
theorem Degree.minimum (hf : Degree d f) (hn : ∃ x, f x = true) :
    1/(2:ℝ)^d ≤ mass (fun x => f x = true) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    rw [Degree] at hf
    have h (y : Cube ι) : f y = true := (hf y x).trans hx
    simp [mass,h,avg_const]
  | succ d ih =>
    by_cases h : ∀ i x, f (flipBit i x) = f x
    · obtain ⟨x,hx⟩ := hn
      have he (y : Cube ι) : f y = true := (constant_of_flips h y x).trans hx
      simp only [mass,he,if_true,avg_const]
      exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans
        (by norm_num)
    push Not at h
    obtain ⟨i,x,hx⟩ := h
    rw [Degree] at hf
    have hd : diff i f x = true := by
      unfold diff
      cases hg : f x <;> cases hg' : f (flipBit i x) <;> simp_all
    have hh := (ih (hf i) ⟨x,hd⟩).trans (diff_mass i f)
    rw [pow_succ,← div_div]
    linarith


/-- Any Boolean function of u disjoint parities has degree at most u.
In a derivative, the bit of the affected block cancels. -/
theorem degree_of_votes {F : Family ι} (hF : Valid F) (hd : F.card ≤ d)
    (hf : ∀ x y, (∀ B ∈ F, vote B x = vote B y) → f x = f y) : Degree d f := by
  induction d generalizing F f with
  | zero =>
    have he : F = ∅ := card_eq_zero.mp (by omega)
    rw [Degree]
    exact fun x y => hf x y (by simp [he])
  | succ d ih =>
    rw [Degree]
    intro i
    by_cases hi : i ∈ positions F
    · obtain ⟨B,hB,hiB⟩ := mem_positions.mp hi
      refine ih (hF.sub (erase_subset B F)) (by rw [card_erase_of_mem hB]; omega) ?_
      intro x y hxy
      have H (A : Finset ι) (ha : A ∈ F) (hne : A ≠ B) : i ∉ A :=
        fun hx => hne (hF.2 _ ha _ hB i hx hiB)
      by_cases h : vote B x = vote B y
      · have hu (A) (ha : A ∈ F) : vote A x = vote A y := by
          by_cases he : A = B
          · exact he.symm ▸ h
          exact hxy A (mem_erase.mpr ⟨he,ha⟩)
        rw [diff,diff,hf _ _ hu,hf (flipBit i x) (flipBit i y)]
        intro A ha
        by_cases h' : i ∈ A
        · rw [vote_flip h',vote_flip h',hu A ha]
        rw [vote_unchanged h',vote_unchanged h',hu A ha]
      have hx : f x = f (flipBit i y) := by
        refine hf _ _ (fun A ha => ?_)
        by_cases he : A = B
        · subst A
          rw [vote_flip hiB]
          cases ex : vote B x <;> cases ey : vote B y <;> simp_all
        rw [vote_unchanged (H A ha he),hxy _ (mem_erase.mpr ⟨he,ha⟩)]
      have hy : f (flipBit i x) = f y := by
        refine hf _ _ (fun A ha => ?_)
        by_cases he : A = B
        · subst A
          rw [vote_flip hiB]
          cases ex : vote B x <;> cases ey : vote B y <;> simp_all
        rw [vote_unchanged (H A ha he),hxy _ (mem_erase.mpr ⟨he,ha⟩)]
      rw [diff,diff,hx,hy,Bool.xor_comm]
    · have hz : diff i f = fun _ => false := by
        funext x
        have he := hf (flipBit i x) x (fun B hB =>
          vote_unchanged (fun h => hi (mem_positions.mpr ⟨B,hB,h⟩)) x)
        simp [diff,he]
      rw [hz]
      exact degree_const _ _

theorem degree_threshold {F : Family ι} (hF : Valid F) (hd : F.card ≤ d) :
    Degree d (threshold F) := by
  apply degree_of_votes hF hd
  intro x y h
  apply Bool.eq_iff_iff.mpr
  simp [threshold,countVotes,voters_eq h]

end Juntas
