import Juntas.Available

/-! Low-degree polynomials cannot vanish on the radius-11 syndrome
image. Each difference consumes one of the eleven available flips
in its symbol. The argument does not need a chosen top monomial. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K I L : Type} [AddCommGroup K] (c : Codec K)
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (G : (I → K) →+ (L → K))

def exhausted (t : I → ℕ) := univ.filter fun i => 11 ≤ t i

omit [DecidableEq I] in
theorem used_bound (t : I → ℕ) : 11*(exhausted t).card ≤ ∑ i, t i := by
  calc
    _ = ∑ _i ∈ exhausted t, 11 := by simp [mul_comm]
    _ ≤ ∑ i ∈ exhausted t, t i := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def availableBox (t : I → ℕ) (x : I → K) := ∀ i, c.weight (x i) + t i ≤ 11

theorem shortening (hG : Robust G) {d : ℕ} {f : BoolFn (L × Bits)}
    (hf : Degree d f) (t : I → ℕ) (hu : ∀ i, t i ≤ 11)
    (ht : 4*(d + ∑ i, t i) ≤ 11*Fintype.card I)
    (hv : ∀ x, availableBox c t x → f (vecBits c L (G x)) = false) :
    ¬ ∃ y, f y = true := by
  induction d generalizing t f with
  | zero =>
    have he := hv 0 (fun i => by simpa using hu i)
    rw [Degree] at hf
    rintro ⟨y,hy⟩
    rw [hf _ y,hy] at he
    contradiction
  | succ d ih =>
    have he := hv 0 (fun i => by simpa using hu i)
    rw [map_zero,vec_zero] at he
    have hb : 4*(exhausted t).card ≤ Fintype.card I := by
      have := used_bound t
      omega
    intro hn
    obtain ⟨p,hp,hx⟩ := usable c G hG (exhausted t) hb f he hn
    have hlt : t p.1 < 11 := by simpa [exhausted] using hp
    let u := fun i => t i + if i = p.1 then 1 else 0
    have hs : ∑ i, u i = (∑ i, t i) + 1 := by simp [u,sum_add_distrib]
    have h₁ (i) : u i ≤ 11 := by
      by_cases h : i = p.1
      · subst i; simp [u]; omega
      simpa [u,h] using hu i
    have h₂ : 4*(d + ∑ i, u i) ≤ 11*Fintype.card I := by rw [hs]; omega
    refine ih (hf.deriv (imageDirection c G p)) u h₁ h₂ ?_ hx
    intro x h
    have h₃ : availableBox c t x := by
      intro i
      specialize h i
      unfold u at h
      omega
    have h₄ : availableBox c t (x + direction c p) := by
      intro i
      specialize h i
      by_cases hi : i = p.1
      · subst i
        have hl := c.subadd (x p.1) (direction c p p.1)
        rw [direction_weight] at hl
        simp only [u,if_true] at h
        rw [Pi.add_apply]
        omega
      rw [Pi.add_apply,direction_out c hi,add_zero]
      exact h₃ i
    rw [derivative,imageDirection,← vec_add,← map_add,hv x h₃,hv _ h₄]
    rfl

variable [DecidableEq K]

def imageMember (x : Cube (L × Bits)) : Bool := member c G ((vecBits c L).symm x)

omit [DecidableEq L] in
@[simp] theorem imageMember_vec (x : L → K) : imageMember c G (vecBits c L x) =
    member c G x := by simp [imageMember]

theorem no_low_vanishing (hG : Robust G) {d : ℕ} (hd : 4*d ≤ 11*Fintype.card I)
    {f : BoolFn (L × Bits)} (hf : Degree d f)
    (hv : ∀ x, imageMember c G x = true → f x = false) : ¬∃ x, f x = true := by
  apply shortening c G hG hf (fun _ => 0) (by simp) (by simpa using hd)
  intro x hx
  apply hv
  rw [imageMember_vec,member,decide_eq_true_eq]
  exact mem_image.mpr ⟨x,c.box_mem.mpr (by simpa [availableBox] using hx),rfl⟩

end Juntas.Decoding
