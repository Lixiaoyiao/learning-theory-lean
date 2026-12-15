import Juntas.Fourier

/-! A sensitive edge gives two disjoint cylinders. Recovery is unchanged
by perturbing a target on less than half its separation. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem flip_agree {S : Finset ι} {x y : Cube ι} (i : ι)
    (h : ∀ j ∈ S, x j = y j) : ∀ j ∈ S, flipBit i x j = flipBit i y j := by
  intro j hj
  simp only [flipBit,shift, h j hj]

theorem influence_zero_iff (f : Cube ι → Bool) (i : ι) :
    influence f i = 0 ↔ ¬ Relevant f i := by
  rw [relevant_iff]
  constructor
  · intro he
    rintro ⟨x,hx⟩
    have hm := mass_mono (P := fun y => y = x) (Q := fun y => f y ≠ f (flipBit i y))
      (fun y h => h.symm ▸ hx)
    change _ ≤ influence f i at hm
    rw [mass_eq,he] at hm
    exact (by positivity : (0:ℝ) < 1 / Fintype.card (Cube ι)).not_ge hm
  · intro hn
    have hh (x : Cube ι) : ¬ f x ≠ f (flipBit i x) := fun h => hn ⟨x,h⟩
    simp [influence,mass,hh,avg_const]

theorem influence_lb {f : Cube ι → Bool} {r : ℕ} (hf : IsJunta f r) {i : ι}
    (h : Relevant f i) : 2 / (2:ℝ)^r ≤ influence f i := by
  obtain ⟨S,hS,hd⟩ := hf
  have hi := hd.mem_of_relevant h
  obtain ⟨x,hx⟩ := relevant_iff.mp h
  let proj := fun y : Cube ι => fun j : S => y j
  have hne : proj x ≠ proj (flipBit i x) := by
    intro he
    have he' : x i = !(x i) := (congrFun he ⟨i,hi⟩).trans (flipBit_self i x)
    cases hx' : x i <;> simp [hx'] at he'
  have hmono (y : Cube ι) :
      (if proj y = proj x then (1 : ℝ) else 0) +
        (if proj y = proj (flipBit i x) then 1 else 0) ≤
        (if f y ≠ f (flipBit i y) then 1 else 0) := by
    have hw (u : Cube ι) (hu : f u ≠ f (flipBit i u)) (hp : proj y = proj u) :
        f y ≠ f (flipBit i y) := by
      have ha : ∀ j ∈ S, y j = u j := fun j hj => congrFun hp ⟨j,hj⟩
      rw [hd y u ha,hd _ _ (flip_agree i ha)]
      exact hu
    by_cases hp : proj y = proj x
    · have hn := hw x hx hp
      simp [hp,hne,hn]
    by_cases hq : proj y = proj (flipBit i x)
    · have hn := hw (flipBit i x) (by rw [flipBit_flipBit]; exact hx.symm) hq
      simp [if_neg hp,if_pos hq,if_pos hn]
    simp only [if_neg hp,if_neg hq,add_zero]
    split <;> norm_num
  have hb := avg_mono hmono
  rw [avg_add] at hb
  have hc (z : Cube S) : avg (fun y => if proj y = z then (1:ℝ) else 0) = 1/2^S.card := by
    rw [← cylinder_mass S z]
    unfold mass
    apply congrArg avg
    funext y
    by_cases hh : (fun i : S => y i) = z <;> simp [proj,hh]
  rw [hc,hc] at hb
  have hm : 2 / (2:ℝ)^r ≤ 2 / (2:ℝ)^S.card :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hS)
  apply le_trans hm
  calc
    _ = 1 / (2:ℝ)^S.card + 1/2^S.card := by ring
    _ ≤ _ := hb
    _ = influence f i := by
      unfold influence mass
      apply congrArg avg
      funext y
      by_cases hh : f y ≠ f (flipBit i y) <;> simp [hh]

def actualSupport (f : Cube ι → Bool) : Finset ι := univ.filter (Relevant f)

theorem depends_actualSupport (f : Cube ι → Bool) : Depends f (actualSupport f) := by
  intro x y h
  suffices ∀ D : Finset ι, ∀ z : Cube ι, (∀ i, i ∉ D → z i = y i) →
      (∀ i ∈ actualSupport f, z i = y i) → f z = f y from
    this univ x (by simp) h
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro z hz _
    exact congrArg f (funext fun i => hz i (by simp))
  | @insert i D hi ih =>
    intro z hz hs
    let w : Cube ι := fun j => if j = i then y j else z j
    have hw (j : ι) (hj : j ≠ i) : z j = w j := by simp [w,hj]
    have he : f z = f w := by
      by_cases hh : z i = y i
      · have : z = w := funext fun j => by
          by_cases hji : j = i
          · simp [w,hji,hh]
          exact hw j hji
        exact congrArg f this
      by_contra hn
      exact hh (hs i (by simp [actualSupport,show Relevant f i from ⟨z,w,hw,hn⟩]))
    rw [he]
    apply ih
    · intro j hj
      by_cases hji : j = i
      · simp [w,hji]
      rw [← hw j hji]
      exact hz j (by simp [hj,hji])
    · intro j hj
      simp [w,hs j hj]

omit [DecidableEq ι] in
theorem actualSupport_min {f : Cube ι → Bool} {S : Finset ι} (h : Depends f S) :
    actualSupport f ⊆ S := fun _ hi => h.mem_of_relevant (mem_filter.mp hi).2

end Juntas
