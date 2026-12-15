import Juntas.Rounding
import Juntas.Batch
import Juntas.RandomColumns

/-! Common denominators are tracked through products, restriction,
mixture and deterministic postprocessing. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {D E : ℕ} {μ : Law X} {ν : Law Y}

theorem uniform_grid (X : Type) [Fintype X] [Nonempty X] :
    Grid (Fintype.card X) (Law.uniform X) :=
  fun _ => ⟨1,by simp [Law.uniform]⟩

theorem Grid.num (h : Grid D μ) (hD : 0 < D) (x : X) :
    ∃ n : ℕ, n ≤ D ∧ μ.w x * D = n := by
  obtain ⟨n,hn⟩ := h x
  rw [hn,div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
  have hx := μ.w_le_one x
  rw [hn,div_le_one (by positivity)] at hx
  exact ⟨n,by exact_mod_cast hx,rfl⟩

theorem Grid.prod (h : Grid D μ) (h' : Grid E ν) :
    Grid (D*E) (μ.prodLaw ν) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := h' y
  exact ⟨u*v,by simp [Law.prodLaw,hu,hv,div_mul_div_comm]⟩

theorem Grid.map (f : X → Y) (h : Grid D μ) : Grid D (μ.map f) := by
  choose n hn using h
  intro y
  refine ⟨∑ x, if f x = y then n x else 0,?_⟩
  rw [Law.map_w,Law.prob,Law.mean,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases he : f x = y <;> simp [he,hn]

theorem Grid.bind {K : X → Law Y} (h : Grid D μ) (hg : ∀ x, Grid E (K x)) :
    Grid (D*E) (μ.bind K) := by
  choose n hn using h
  choose m hm using hg
  intro y
  exact ⟨∑ x, n x * m x y,by simp [Law.bind,Law.mean,hn,hm,div_mul_div_comm,sum_div]⟩

theorem Grid.pi [DecidableEq I] {K : I → Law X} (h : ∀ i, Grid D (K i)) :
    Grid (D^Fintype.card I) (Law.piLaw K) := by
  choose n hn using h
  intro x
  exact ⟨∏ i, n i (x i),by simp [Law.piLaw,hn,prod_div_distrib]⟩

theorem Grid.iid (h : Grid D μ) (n : ℕ) : Grid (D^n) (μ.iid n) := by
  simpa only [Fintype.card_fin] using (Grid.pi (I := Fin n) (K := fun _ => μ) (fun _ => h))

theorem Grid.restrict (h : Grid D μ) (hD : 0 < D)
    {P : X → Prop} (hp : 0 < μ.prob P) :
    ∃ n : ℕ, 0 < n ∧ n ≤ D ∧ Grid n (μ.condition P hp) := by
  choose m hm using h
  let n := ∑ x, if P x then m x else 0
  have he : μ.prob P = n/(D:ℝ) := by
    rw [Law.prob,Law.mean]
    unfold n
    rw [Nat.cast_sum,sum_div]
    exact sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx,hm]
  have hn : 0 < n := by
    by_contra! hu
    rw [he,Nat.eq_zero_of_le_zero hu,Nat.cast_zero,zero_div] at hp
    exact (lt_irrefl _ hp)
  have hl := μ.prob_le_one P
  rw [he,div_le_one (by positivity)] at hl
  refine ⟨n,hn,by exact_mod_cast hl,fun x => ?_⟩
  by_cases hx : P x
  · refine ⟨m x,?_⟩
    simp only [Law.condition,hx,if_true,hm,he]
    field_simp
  exact ⟨0,by simp [Law.condition,hx]⟩

end Juntas
