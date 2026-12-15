import DT.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Unnormalised finite entropy and mutual information in nats. Entropy
is the sum of surprises, not their average. This convention also handles
empty posterior cells without case splits in the reveal recursion. -/
namespace DT.Info
open Finset
noncomputable section

variable {A B C : Type} [DecidableEq B] [DecidableEq C]
variable (s : Finset A) (f : A → B) (g : A → C)

def fibre (b : B) := s.filter fun a => f a = b

def freq (a : A) : ℝ := ((fibre s f (f a)).card : ℝ)

def surprise (a : A) := Real.log (s.card : ℝ) - Real.log (freq s f a)

def entropy := ∑ a ∈ s, surprise s f a

def drop := entropy s f - ∑ c ∈ s.image g, entropy (fibre s g c) f

theorem freq_pos {a : A} (h : a ∈ s) : 0 < freq s f a := by
  have hm : a ∈ fibre s f (f a) := mem_filter.mpr ⟨h,rfl⟩
  unfold freq
  exact_mod_cast (card_pos.mpr ⟨a,hm⟩ : 0 < (fibre s f (f a)).card)

theorem partition (w : A → ℝ) :
    (∑ b ∈ s.image f, ∑ i ∈ fibre s f b, w i) = ∑ i ∈ s, w i :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) _

theorem partition_card :
    (∑ b ∈ s.image f, ((fibre s f b).card : ℝ)) = (s.card : ℝ) := by
  simpa using partition s f (fun _ => 1)

/-- Charge a weight once per occupied fibre, split evenly among its points. -/
theorem sum_over_values (w : B → ℝ) :
    (∑ b ∈ s.image f, w b) = ∑ i ∈ s, w (f i) / freq s f i := by
  apply sum_image'
  intro i hi
  have hn := freq_pos s f hi
  have same (j) (hj : j ∈ fibre s f (f i)) :
      w (f j) / freq s f j = w (f i) / freq s f i := by
    unfold freq
    rw [(mem_filter.mp hj).2]
  change w (f i) = ∑ j ∈ fibre s f (f i), w (f j) / freq s f j
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
  exact (mul_div_cancel₀ _ hn.ne').symm

theorem entropy_nonneg : 0 ≤ entropy s f := by
  refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
  exact Real.log_le_log (freq_pos s f hi)
    (Nat.cast_le.mpr (card_filter_le ..))

theorem entropy_bound {H : ℕ} (hp : 0 < H) (h : (s.image f).card ≤ H) :
    entropy s f ≤ (s.card : ℝ) * Real.log H := by
  have hH : 0 < (H : ℝ) := by exact_mod_cast hp
  have hh (i) (hi : i ∈ s) : surprise s f i ≤
      Real.log (H : ℝ) - 1 + ((s.card : ℝ) / H) * (1 / freq s f i) := by
    have hN : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
    have hn := freq_pos s f hi
    have ht := Real.log_le_sub_one_of_pos (div_pos (div_pos hN hH) hn)
    rw [Real.log_div (div_pos hN hH).ne' hn.ne', Real.log_div hN.ne' hH.ne'] at ht
    unfold surprise
    rw [one_div,← div_eq_mul_inv]
    linarith
  have hi := sum_over_values s f (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hi
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib, ← mul_sum, ← hi, sum_const, nsmul_eq_mul]
  have aux : ((s.card : ℝ) / H) * (s.image f).card ≤ (s.card : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))
    exact le_of_eq (div_mul_cancel₀ _ hH.ne')
  linarith

theorem drop_sum :
    drop s f g = ∑ i ∈ s, (Real.log (s.card : ℝ) - Real.log (freq s f i)
        - (Real.log (freq s g i) - Real.log (freq s (fun j => (f j,g j)) i))) := by
  unfold drop
  rw [sum_sub_distrib]
  unfold entropy
  congr 1
  apply sum_image' (g := g)
  intro i _
  apply sum_congr rfl
  intro j hj
  have eq : g j = g i := (mem_filter.mp hj).2
  have hf : fibre (fibre s g (g i)) f (f j) =
      fibre s (fun x => (f x,g x)) (f j,g j) := by
    ext k
    simp [fibre,eq]
    tauto
  unfold surprise freq
  rw [hf]
  simp only [eq]

/-- Any impossible cross pair has a definite information cost. The proof
uses the support of the joint distribution, without any alphabet bound. -/
theorem missing_pairs [DecidableEq A] (bad : Finset (A × A))
    (sub : bad ⊆ s ×ˢ s)
    (apart : ∀ i j, (i,j) ∈ bad → ∀ k ∈ s, f k = f i → g k ≠ g j) :
    (bad.card : ℝ) ≤ (s.card : ℝ) * drop s f g := by
  let key := fun a => (f a,g a)
  let rect := fun b : B × C => fibre s f b.1 ×ˢ fibre s g b.2
  let covered := (s.image key).biUnion rect
  have sep : (↑(s.image key) : Set (B × C)).PairwiseDisjoint rect := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ ha hb
    obtain ⟨ai,aj⟩ := mem_product.mp ha
    obtain ⟨bi,bj⟩ := mem_product.mp hb
    exact hn (Prod.ext ((mem_filter.mp ai).2.symm.trans (mem_filter.mp bi).2)
      ((mem_filter.mp aj).2.symm.trans (mem_filter.mp bj).2))
  have dis : Disjoint bad covered := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hb hc
    obtain ⟨k,hk,m⟩ := mem_biUnion.mp hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨a,b⟩ := mem_product.mp m
    exact apart i j hb z hz (mem_filter.mp a).2.symm (mem_filter.mp b).2.symm
  have hs : covered ⊆ s ×ˢ s := by
    intro a ha
    obtain ⟨k,_,h⟩ := mem_biUnion.mp ha
    obtain ⟨i,j⟩ := mem_product.mp h
    exact mem_product.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp j).1⟩
  have sz := card_le_card (union_subset sub hs)
  rw [card_union_of_disjoint dis,card_product] at sz
  have sz' : (bad.card : ℝ) + (covered.card : ℝ) ≤ (s.card : ℝ) * s.card := by
    exact_mod_cast sz
  have how : (covered.card : ℝ) = ∑ i ∈ s, freq s f i * freq s g i / freq s key i := by
    unfold covered
    rw [card_biUnion sep,Nat.cast_sum]
    rw [sum_over_values s key (fun b => ((rect b).card : ℝ))]
    simp [rect,card_product,key,freq]
  have pt (i) (hi : i ∈ s) :
      (s.card : ℝ) - freq s f i * freq s g i / freq s key i ≤
        s.card * (Real.log s.card - Real.log (freq s f i)
          - (Real.log (freq s g i) - Real.log (freq s key i))) := by
    have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
    have hf := freq_pos s f hi
    have hg := freq_pos s g hi
    have hk := freq_pos s key hi
    have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hf hg) (mul_pos hk hn))
    rw [Real.log_div (mul_pos hf hg).ne' (mul_pos hk hn).ne',
      Real.log_mul hf.ne' hg.ne', Real.log_mul hk.ne' hn.ne'] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hn.le
    rw [mul_sub, mul_sub, ← div_div, mul_div_cancel₀ _ hn.ne'] at hmul
    linarith
  have sum := sum_le_sum pt
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← how, ← mul_sum] at sum
  rw [drop_sum]
  exact le_trans (by linarith : (bad.card : ℝ) ≤ (s.card : ℝ) * s.card - covered.card) sum

end
end DT.Info
