import Juntas.RandomColumns

/-! Elementary support reduction for a finite stochastic channel.
A representation using a minimum number of positive atoms admits
no nonzero real linear relation between the selected output laws. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Mixtures
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (K : X → Law Y) (ok : X → Prop)

def live (μ : Law I) := univ.filter fun i => 0 < μ.w i
@[simp] theorem mem_live {μ : Law I} {i : I} : i ∈ live μ ↔ 0 < μ.w i := by
  simp [live]

def trim (μ : Law I) : Law ↥(live μ) where
  w x := μ.w x.val
  nonneg x := μ.nonneg _
  total := by
    rw [sum_coe_sort (live μ) μ.w]
    refine (sum_subset (subset_univ _) ?_).trans μ.total
    exact fun i _ hi => le_antisymm (le_of_not_gt (mem_live.not.mp hi)) (μ.nonneg i)

theorem trim_bind (μ : Law I) (P : I → Law Y) :
    (trim μ).bind (fun x => P x.val) = μ.bind P := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_bind,Law.mean_bind]
  change (∑ i : live μ, μ.w i • (P i).mean g) = _
  rw [sum_coe_sort (live μ) (fun i => μ.w i • (P i).mean g)]
  simp only [smul_eq_mul]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have he : μ.w i = 0 := le_antisymm (le_of_not_gt (mem_live.not.mp hi)) (μ.nonneg i)
  rw [he,zero_mul]

def Sized (ν : Law Y) (n : ℕ) :=
  ∃ (I : Type) (_i : Fintype I) (f : I → X) (μ : Law I),
    Fintype.card I = n ∧ (∀ i, ok (f i)) ∧ (∀ i, 0 < μ.w i) ∧
      μ.bind (K ∘ f) = ν

omit [Fintype X] in
theorem sized (f : I → X) (μ : Law I) (h : ∀ i, 0 < μ.w i → ok (f i)) :
    Sized K ok (μ.bind (K ∘ f)) (live μ).card :=
  ⟨↥(live μ),inferInstance,fun i => f i.val,trim μ,Fintype.card_coe _,
    fun i => h i.val (mem_live.mp i.property),fun i => (mem_live (μ := μ)).mp i.property,trim_bind μ (K ∘ f)⟩

def Null (P : I → Law Y) (c : I → ℝ) :=
  ∀ y, ∑ i, c i * (P i).w y = 0

theorem null_sum {P : I → Law Y} {c : I → ℝ} (h : Null P c) :
    ∑ i, c i = 0 := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => h y)
  rw [sum_comm] at hh
  simpa only [← mul_sum,Law.total,mul_one,sum_const_zero] using hh

theorem cancel (μ : Law I) (hμ : ∀ i, 0 < μ.w i) {P : I → Law Y}
    {c : I → ℝ} (h : Null P c) (hp : ∃ i, 0 < c i) :
    ∃ μ' : Law I, μ'.bind P = μ.bind P ∧ (live μ').card < Fintype.card I := by
  let S := univ.filter fun i => 0 < c i
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,hm⟩ := exists_min_image S (fun i => μ.w i / c i)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj' := (mem_filter.mp hj).2
  let a := μ.w j / c j
  have ha : 0 < a := div_pos (hμ _) hj'
  let ν : Law I := {
    w k := μ.w k - a*c k
    nonneg k := by
      apply sub_nonneg.mpr
      by_cases he : 0 < c k
      · exact (le_div_iff₀ he).mp (hm k (mem_filter.mpr ⟨mem_univ _,he⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt he)).trans (μ.nonneg _)
    total := by rw [sum_sub_distrib,μ.total,← mul_sum,null_sum h,mul_zero,sub_zero] }
  refine ⟨ν,?_,?_⟩
  · apply Law.ext
    intro y
    change (∑ k, (μ.w k-a*c k)*(P k).w y) = ∑ k, μ.w k * (P k).w y
    simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,h y,mul_zero,sub_zero]
  have he : ν.w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hj'.ne').symm
  have hn : j ∉ live ν := by simp [he]
  exact (card_lt_card (ssubset_iff_of_subset (subset_univ _) |>.mpr
    ⟨j,mem_univ _,hn⟩)).trans_eq (card_univ)


theorem minimal (μ : Law X) (h : ∀ x, 0 < μ.w x → ok x) :
    ∃ (I : Type) (_i : Fintype I) (f : I → X) (π : Law I),
      (∀ i, ok (f i)) ∧ π.bind (K ∘ f) = μ.bind K ∧
      (∀ c : I → ℝ, Null (K ∘ f) c → c = 0) := by
  have hex : ∃ n, Sized K ok (μ.bind K) n := ⟨_,sized K ok id μ h⟩
  obtain ⟨I,i,f,π,he,hf,hπ,hb⟩ := Nat.find_spec hex
  refine ⟨I,i,f,π,hf,hb,?_⟩
  have no_pos (c) (hc : Null (K ∘ f) c) : ¬∃ j, 0 < c j := by
    intro hpos
    obtain ⟨π',h₀,h₁⟩ := cancel π hπ hc hpos
    have hs := sized K ok f π' (fun j _ => hf j)
    rw [h₀,hb] at hs
    exact (Nat.find_min hex (h₁.trans_eq he)) hs
  intro c hc
  have he' : Null (K ∘ f) (-c) := by
    intro y
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,hc y,neg_zero]
  funext j
  exact le_antisymm (le_of_not_gt (fun hj => no_pos _ hc ⟨j,hj⟩))
    (le_of_not_gt (fun hj => no_pos _ he' ⟨j,neg_pos.mpr hj⟩))

end Juntas.Mixtures
