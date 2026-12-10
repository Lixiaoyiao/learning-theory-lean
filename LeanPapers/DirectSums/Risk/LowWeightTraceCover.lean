import LeanPapers.DirectSums.Risk.TraceCode
import Mathlib.Data.Fin.Embedding

/-! The multiscale covers for the retained labels of the comparison traces. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem natarajanAtMost_inl {X Y B : Type*} {H : Set (X → Y)} {v : ℕ}
    (hH : natarajanAtMost H v) : natarajanAtMost ((fun (h : X → Y) x => (Sum.inl (h x) : Y ⊕ B)) '' H) v := by
  intro m x hs
  obtain ⟨lab, hne, hsel⟩ := hs
  have hinl (i : Fin m) (b : Bool) : ∃ y, lab i b = Sum.inl y := by
    obtain ⟨_, ⟨f, hf, rfl⟩, hh⟩ := hsel (fun _ => b)
    exact ⟨f (x i), (hh i).symm⟩
  choose y hy using hinl
  apply hH m x
  refine ⟨y, fun i he => hne i ((hy i false).trans ((congrArg Sum.inl he).trans (hy i true).symm)), fun b => ?_⟩
  obtain ⟨_, ⟨f, hf, rfl⟩, hh⟩ := hsel b
  exact ⟨f, hf, fun i => Sum.inl.inj ((hh i).trans (hy i (b i)))⟩

/-- Retain precisely the defined labels that lie in the prescribed local menu. -/
def retainPartialTrace {I Y : Type*} (menu : I → Finset Y) (f : I → Option Y) (i : I) : Option Y :=
  (f i).bind (fun y => if y ∈ menu i then some y else none)

/-- Per-coordinate relabeling gives the dyadic cover for arbitrary local menus.
Unused symbols of the common alphabet are kept distinct as padding. -/
theorem exists_localMenu_dyadic_cover {I X Y : Type*} [Fintype I]
    {H : Set (X → Y)} {v K : ℕ} (hv : 0 < v) (hH : natarajanAtMost H v) (hK : 0 < K)
    (x : I → X) (menu : I → Finset Y) (hmenu : ∀ i, (menu i).card ≤ K) (fallback : Y)
    (F : Set (I → Option Y))
    (hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i y, f i = some y → h (x i) = y)
    (p : Law I) (j : ℕ) :
    ∃ C : Finset (I → Y), (C.card : ℝ) ≤ Real.exp (1474560*(v : ℝ)*(Real.log (2*(K : ℝ)))^2*((j : ℝ)+6)^2) ∧
      ∀ f ∈ F, ∃ g ∈ C, partialMulticlassLoss p (retainPartialTrace menu f) g ≤ (1/2 : ℝ)^j := by
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  let label (i : I) : ↥(menu i) ↪ Fin K := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hmenu i))
  let decode (i : I) : Fin K → Y ⊕ Fin K :=
    Function.extend (label i) (fun y => Sum.inl y.val) Sum.inr
  have hlabel (i : I) (a : ↥(menu i)) : decode i (label i a) = Sum.inl a.val :=
    (label i).injective.extend_apply (fun y => Sum.inl y.val) Sum.inr a
  have hpad (i : I) (b : Fin K) (hb : ¬∃ a, label i a = b) : decode i b = Sum.inr b :=
    Function.extend_apply' (fun y => Sum.inl y.val) Sum.inr b hb
  have hinj (i : I) : Function.Injective (decode i) := by
    intro a b h
    by_cases ha : ∃ y, label i y = a
    · obtain ⟨y, rfl⟩ := ha
      rw [hlabel] at h
      by_cases hb : ∃ y, label i y = b
      · obtain ⟨z, rfl⟩ := hb
        rw [hlabel] at h
        exact congrArg (label i) (Subtype.ext (Sum.inl.inj h))
      · rw [hpad _ _ hb] at h
        cases h
    · rw [hpad _ _ ha] at h
      by_cases hb : ∃ y, label i y = b
      · obtain ⟨z, rfl⟩ := hb
        rw [hlabel] at h
        cases h
      · rw [hpad _ _ hb] at h
        exact Sum.inr.inj h
  let enc (f : I → Option Y) (i : I) : Option (Fin K) :=
    (f i).bind (fun y => if hy : y ∈ menu i then some (label i ⟨y,hy⟩) else none)
  let H' : Set (X → Y ⊕ Fin K) := (fun h z => Sum.inl (h z)) '' H
  have hF' : ∀ f ∈ enc '' F, ∃ h ∈ H', ∀ i a, f i = some a → h (x i) = decode i a := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h, hh, hfit⟩ := hF f hf
    refine ⟨fun z => Sum.inl (h z), ⟨h, hh, rfl⟩, fun i a ha => ?_⟩
    cases hi : f i with
    | none => simp [enc, hi] at ha
    | some y =>
      by_cases hy : y ∈ menu i
      · have he : label i ⟨y,hy⟩ = a := by simpa [enc, hi, hy] using ha
        rw [← he, hlabel]
        exact congrArg Sum.inl (hfit i y hi)
      · simp [enc, hi, hy] at ha
  have hH' : natarajanAtMost H' v := natarajanAtMost_inl hH
  obtain ⟨C, hcard, hfit⟩ := exists_multiclass_dyadic_cover hv hH' x decode hinj (enc '' F) hF' p j
  let recover (g : I → Fin K) (i : I) := (decode i (g i)).elim id (fun _ => fallback)
  refine ⟨C.image recover, ?_, fun f hf => ?_⟩
  · exact (show ((C.image recover).card : ℝ) ≤ C.card by exact_mod_cast Finset.card_image_le).trans
      (by simpa only [Fintype.card_fin] using hcard)
  · obtain ⟨g,hg,hs⟩ := hfit (enc f) ⟨f, hf, rfl⟩
    refine ⟨recover g, Finset.mem_image.mpr ⟨g, hg, rfl⟩, (p.expect_mono ?_).trans hs⟩
    intro i
    change (retainPartialTrace menu f i).elim 0 (fun a => error (recover g i) a) ≤
      (enc f i).elim 0 (fun a => error (g i) a)
    cases hi : f i with
    | none => simp [retainPartialTrace, enc, hi]
    | some y =>
      by_cases hy : y ∈ menu i
      · simp only [retainPartialTrace, enc, hi, Option.bind_some, if_pos hy, dif_pos hy, Option.elim_some]
        by_cases he : g i = label i ⟨y,hy⟩
        · have hrec : recover g i = y := by simp [recover, he, hlabel]
          simp [error, he, hrec]
        · simpa only [error, if_neg he] using error_le_one (recover g i) y
      · simp [retainPartialTrace, enc, hi, hy]

/-- Labels kept by the paper's cutoff `W ≤ 2^j` on positive menu masses. -/
def lowWeightMenu {Y : Type*} [Fintype Y] (w : Law Y) (j : ℕ) : Finset Y :=
  Finset.univ.filter (fun a => 0 < w.mass a ∧ w.mass a ^ (-(1/8 : ℝ)) ≤ (2 : ℝ)^j)

theorem lowWeightMenu_card_le {Y : Type*} [Fintype Y] (w : Law Y) (j : ℕ) :
    (lowWeightMenu w j).card ≤ 2^(8*j) := by
  have hpoint (y : Y) (hy : y ∈ lowWeightMenu w j) : ((2 : ℝ)^(8*j))⁻¹ ≤ w.mass y := by
    obtain ⟨hp, hw⟩ := (Finset.mem_filter.mp hy).2
    have he : (w.mass y ^ (-(1/8 : ℝ)))^8 = (w.mass y)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num [Real.rpow_neg_one]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hw 8
    rw [he, ← pow_mul, Nat.mul_comm j 8] at hpow
    exact (inv_le_comm₀ hp (by positivity)).mp hpow
  have hsum : ((lowWeightMenu w j).card : ℝ) * ((2 : ℝ)^(8*j))⁻¹ ≤ 1 := by
    calc
      _ = ∑ _a ∈ lowWeightMenu w j, ((2 : ℝ)^(8*j))⁻¹ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ lowWeightMenu w j, w.mass a := Finset.sum_le_sum hpoint
      _ ≤ 1 := by
        rw [← w.sum_mass]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => w.mass_nonneg a)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at hsum
  exact_mod_cast hsum

private def uniformTracePositions {m : ℕ} (hm : 0 < m) : Law (Fin m) where
  mass _ := (m : ℝ)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm']

/-- Step 3's multiscale trace cover. The number of low-weight errors is at most
`m * 2⁻ʲ`, with entropy `O(v (j+1)^4)` uniformly over the label alphabet. -/
theorem exists_lowWeightTrace_cover {X Y : Type*} [Fintype Y] {H : Set (X → Y)} {v m : ℕ}
    (hv : 0 < v) (hH : natarajanAtMost H v) (hm : 0 < m)
    (x : Fin m → X) (w : Fin m → Law Y) (fallback : Y) (F : Set (Fin m → Option Y))
    (hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i y, f i = some y → h (x i) = y) (j : ℕ) :
    ∃ C : Finset (Fin m → Y), (C.card : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+1)^4) ∧
      ∀ f ∈ F, ∃ g ∈ C,
        (∑ i, (retainPartialTrace (fun i => lowWeightMenu (w i) j) f i).elim 0 (fun a => error (g i) a)) ≤
          (m : ℝ)*(1/2 : ℝ)^j := by
  let K := 2^(8*j)
  let p := uniformTracePositions hm
  obtain ⟨C, hcard, hfit⟩ := exists_localMenu_dyadic_cover hv hH (K := K) (by positivity) x
    (fun i => lowWeightMenu (w i) j) (fun i => lowWeightMenu_card_le (w i) j) fallback F hF p j
  refine ⟨C, hcard.trans (Real.exp_le_exp.mpr ?_), fun f hf => ?_⟩
  · let L := Real.log (2*(K : ℝ))
    have hL : L = (1+8*(j : ℝ))*Real.log 2 := by
      unfold L K
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have hL₀ : 0 ≤ L := by rw [hL]; positivity
    have hL₁ : L ≤ 8*((j : ℝ)+1) := by
      rw [hL]
      have he := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 1+8*(j : ℝ) by positivity)
      linarith
    have hj : (j : ℝ)+6 ≤ 6*((j : ℝ)+1) := by linarith [show 0 ≤ (j : ℝ) by positivity]
    have hsquare := mul_le_mul (pow_le_pow_left₀ hL₀ hL₁ 2)
      (pow_le_pow_left₀ (show 0 ≤ (j : ℝ)+6 by positivity) hj 2) (sq_nonneg _) (sq_nonneg _)
    calc
      _ = (1474560*(v : ℝ))*(L^2*((j : ℝ)+6)^2) := by unfold L; ring
      _ ≤ (1474560*(v : ℝ))*((8*((j : ℝ)+1))^2*(6*((j : ℝ)+1))^2) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = _ := by ring
  · obtain ⟨g,hg,he⟩ := hfit f hf
    refine ⟨g,hg,?_⟩
    change (∑ i, (m : ℝ)⁻¹ * ((retainPartialTrace (fun i => lowWeightMenu (w i) j) f i).elim 0
      (fun a => error (g i) a))) ≤ _ at he
    rw [← Finset.mul_sum] at he
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ (m : ℝ) by positivity)
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rwa [← mul_assoc, mul_inv_cancel₀ hm', one_mul] at hb

end LeanPapers.DirectSums.Risk
