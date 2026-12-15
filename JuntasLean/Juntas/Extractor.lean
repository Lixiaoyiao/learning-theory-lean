import Juntas.Joint
import Juntas.Channel

/-! Leftover hashing with public seed, leakage and a possibly weaker
collision hypothesis on inputs carrying the same short tag. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {A X T Y Z : Type} [Fintype A] [Fintype X] [Fintype T] [Fintype Y] [Fintype Z]
    [Nonempty Y]

def collision (μ : Law X) := ∑ x, μ.w x ^ 2

theorem collision_hash (μ : Law X) (f : X → Z) :
    collision (μ.map f) = μ.mean fun x => μ.mean fun y => if f y = f x then 1 else 0 := by
  have he : collision (μ.map f) = (μ.map f).mean (μ.map f).w := by
    simp [collision,Law.mean,pow_two]
  rw [he,Law.mean_map]
  apply congrArg μ.mean
  funext x
  rw [Law.map_w,Law.prob]

def keyed (μ : Law X) (tag : X → Z) (F : A → X → Y) (a : A) :=
  μ.map fun x => (F a x,tag x)

omit [Fintype A] in
theorem energy_keyed (μ : Law X) (tag : X → Z) (F : A → X → Y) (a : A) :
    energy (keyed μ tag F a) ((Law.uniform Y).prodLaw (μ.map tag)) =
      collision (keyed μ tag F a) - (1 / (Fintype.card Y : ℝ)) * collision (μ.map tag) := by
  let p := keyed μ tag F a
  let r := μ.map tag
  let q := (Law.uniform Y).prodLaw r
  let u := 1 / (Fintype.card Y : ℝ)
  have he : p.mean q.w = q.mean q.w := by
    unfold p keyed
    rw [Law.mean_map]
    conv_rhs => unfold q; rw [Law.mean_prodLaw]
    change μ.mean (fun x => u * r.w (tag x)) = (Law.uniform Y).mean (fun _ =>
      r.mean (fun z => u * r.w z))
    rw [Law.mean_const,show r.mean (fun z => u*r.w z) = μ.mean (fun x => u*r.w (tag x))
      from Law.mean_map _ _ _]
  have ht : q.mean q.w = u * collision r := by
    unfold q
    rw [Law.mean_prodLaw]
    change (Law.uniform Y).mean (fun _ => r.mean (fun z => u*r.w z)) = _
    rw [Law.mean_const,Law.mean_smul]
    simp [Law.mean,collision,pow_two]
  have hh : energy p q = collision p - p.mean q.w - p.mean q.w + q.mean q.w := by
    simp only [energy,collision,Law.mean,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he,ht] at hh
  exact hh.trans (by change _ = collision p - u*collision r; ring)

theorem hash_energy (p : Law A) (μ : Law X) (tag : X → Z) (key : X → T)
    (F : A → X → Y)
    (h : ∀ x y, key x ≠ key y → p.prob (fun a => F a x = F a y) ≤ 1/(Fintype.card Y : ℝ)) :
    p.mean (fun a => energy (keyed μ tag F a) ((Law.uniform Y).prodLaw (μ.map tag))) ≤
      collision (μ.map key) := by
  let u := 1 / (Fintype.card Y:ℝ)
  simp_rw [energy_keyed]
  rw [Law.mean_sub,Law.mean_const,sub_le_iff_le_add]
  simp only [keyed,collision_hash]
  rw [← Law.mean_smul,← Law.mean_add,Law.mean_comm p μ]
  apply μ.mean_mono
  intro x
  rw [Law.mean_comm p μ,← Law.mean_smul,← Law.mean_add]
  apply μ.mean_mono
  intro y
  change p.mean (fun a => @ite ℝ ((F a y,tag y) = (F a x,tag x)) (Classical.propDecidable _) 1 0) ≤
    (if key y = key x then 1 else 0) + u * (if tag y = tag x then 1 else 0)
  by_cases ht : tag y = tag x
  · have he : p.mean (fun a => @ite ℝ ((F a y,tag y) = (F a x,tag x)) (Classical.propDecidable _) 1 0) =
        p.prob (fun a => F a y = F a x) := by
      apply congrArg p.mean
      funext a
      by_cases hx : F a y = F a x <;> simp [ht,hx]
    rw [he,if_pos ht,mul_one]
    split
    · exact le_trans (p.prob_le_one _) (le_add_of_nonneg_right (by unfold u; positivity))
    · rename_i hn; rw [zero_add]; exact h y x hn
  simp [ht]
  split <;> norm_num

theorem collision_le {μ : Law X} {d : ℝ} (hd : ∀ x, μ.w x ≤ d) : collision μ ≤ d := by
  have hh := μ.mean_le hd
  simpa only [collision,Law.mean,pow_two] using hh

theorem leakage_hash (p : Law A) (μ : Law X) (tag : X → Z) (key : X → T)
    (F : A → X → Y)
    (h : ∀ x y, key x ≠ key y → p.prob (fun a => F a x = F a y) ≤ 1/(Fintype.card Y : ℝ))
    {d : ℝ} (hd : ∀ t, (μ.map key).w t ≤ d) :
    JointClose (Real.sqrt ((Fintype.card Y:ℝ) * Fintype.card Z * d)/2) p (keyed μ tag F)
      (fun _ => (Law.uniform Y).prodLaw (μ.map tag)) := by
  simpa only [Fintype.card_prod,Nat.cast_mul] using
    joint_of_energy p _ _ ((hash_energy p μ tag key F h).trans (collision_le hd))


theorem hash_simple (p : Law A) (μ : Law X) (key : X → T)
    (F : A → X → Y)
    (h : ∀ x y, key x ≠ key y → p.prob (fun a => F a x = F a y) ≤ 1/(Fintype.card Y : ℝ))
    {d : ℝ} (hd : ∀ t, (μ.map key).w t ≤ d) :
    JointClose (Real.sqrt ((Fintype.card Y:ℝ) * d)/2) p
      (fun a => μ.map (F a)) (fun _ => Law.uniform Y) := by
  have hh := leakage_hash p μ (fun _ => ()) key F h hd
  rw [Fintype.card_unit,Nat.cast_one,mul_one] at hh
  intro g hg
  specialize hh (fun a z => g a z.1) (fun a z => hg a _)
  simpa only [keyed,Law.mean_map,Law.mean_prodLaw,Law.mean_const] using hh

theorem hash_uniform [Nonempty X] (p : Law A) (F : A → X → Y)
    (h : ∀ x y, x ≠ y → p.prob (fun a => F a x = F a y) ≤ 1/(Fintype.card Y : ℝ)) :
    JointClose (Real.sqrt ((Fintype.card Y:ℝ) / Fintype.card X)/2) p
      (fun a => (Law.uniform X).map (F a)) (fun _ => Law.uniform Y) := by
  have he : (Law.uniform X).map id = Law.uniform X := by
    apply Law.ext_mean
    intro g
    rw [Law.mean_map]
    rfl
  rw [← mul_one_div (Fintype.card Y : ℝ)]
  apply hash_simple p (Law.uniform X) id F h
  intro x
  rw [he]
  exact le_rfl

end Juntas
