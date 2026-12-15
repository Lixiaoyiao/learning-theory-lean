import Juntas.IntegerScan
import Juntas.Pairs

/-! End-to-end recovery under the low-weight witness condition.
The numerical threshold in the implementation is integral. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d r m : ℕ} {f : Cube ι → Bool}

def Witnessed (f : Cube ι → Bool) (d : ℕ) :=
  ∀ i, Relevant f i →
    ∃ s, s i = true ∧ hat (signBit ∘ f) s ≠ 0 ∧ wt s ≤ d

def test (f : Cube ι → Bool) (s x : Cube ι) := signBit (f x) * chi s x

theorem scan_exact (hf : IsJunta f r) (hw : Witnessed f d)
    (hm : 0 < m) (xs : Fin m → Cube ι)
    (ha : ∀ s, |empirical (test f s) xs - hat (signBit ∘ f) s| < radius r) :
    scan d r xs (f ∘ xs) = actualSupport f := by
  have he (S : Finset ι) :
      marked r xs (f ∘ xs) S ↔ hat (signBit ∘ f) (mask S) ≠ 0 := by
    rw [marked_iff hm]
    have hu := ha (mask S)
    change radius r < |empirical (test f (mask S)) xs| ↔ _
    constructor
    · intro h hn
      rw [hn,sub_zero] at hu
      exact not_lt_of_ge h.le hu
    intro hn
    have ht := coefficient_lower hf hn
    have hh := abs_abs_sub_abs_le_abs_sub (empirical (test f (mask S)) xs)
      (hat (signBit ∘ f) (mask S))
    have hh' := (abs_lt.mp (hh.trans_lt hu)).1
    have hz : 1/(2:ℝ)^r = 2 * radius r := by unfold radius; field_simp
    linarith
  ext i
  rw [scanned]
  constructor
  · rintro ⟨S,hi,_,h⟩
    have hs := hat_supported (depends_actualSupport f) ((he S).mp h)
    rw [supp_mask] at hs
    exact hs hi
  intro hi
  obtain ⟨s,hi,h₁,h₂⟩ := hw i (mem_filter.mp hi).2
  exact ⟨supp s,mem_supp.mpr hi,h₂,(he _).mpr (by rwa [mask_supp])⟩

theorem error (hf : IsJunta f r) (hw : Witnessed f d) :
    mass (fun xs : Fin (count (Fintype.card ι) r) → Cube ι =>
      scan d r xs (f ∘ xs) ≠ actualSupport f) ≤ 1/16 := by
  have hh (s x : Cube ι) : |test f s x - 0| ≤ 1 := by simp [test,abs_mul,abs_character]
  have he := Law.simultaneous (Law.uniform _) hh (by norm_num) (radius_pos r)
    (count_pos (Fintype.card ι) r)
  rw [Law.mass_iid_uniform,Law.prob_uniform] at he
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    Law.mean_uniform] at he
  refine le_trans (mass_mono ?_) (he.trans (risk_bound (Fintype.card ι) r))
  intro xs hn
  by_contra hh'
  exact hn (scan_exact hf hw (count_pos _ _) xs (fun s => lt_of_not_ge fun h => hh' ⟨s,h⟩))

def recover (d r : ℕ) (x : Fin m → Cube ι) (y : Fin m → Bool)
    (z : Fin (draws r) → Cube ι) (w : Fin (draws r) → Bool) : Cube ι → Bool :=
  lookup z w (scan d r x y)

theorem exact_learning (hf : IsJunta f r) (hw : Witnessed f d) :
    2/3 ≤ mass (fun z : (Fin (count (Fintype.card ι) r) → Cube ι) ×
      (Fin (draws r) → Cube ι) => recover d r z.1 (f ∘ z.1) z.2 (f ∘ z.2) = f) := by
  have hs := error hf hw
  obtain ⟨S,hr,h⟩ := hf
  have hc := uncovered_le (actualSupport f) ((card_le_card (actualSupport_min h)).trans hr)
  let P (x : Fin (count (Fintype.card ι) r) → Cube ι) :=
    scan d r x (f ∘ x) ≠ actualSupport f
  let Q (y : Fin (draws r) → Cube ι) := ¬ Covers y (actualSupport f)
  rw [← Law.prob_uniform,← Law.uniform_prod]
  rw [← Law.prob_uniform] at hs hc
  have hp := (Law.prob_fst (Law.uniform _) (Law.uniform (Fin (draws r) → Cube ι)) P).le.trans hs
  have hq := (Law.prob_snd (Law.uniform (Fin (count (Fintype.card ι) r) → Cube ι))
    (Law.uniform _) Q).le.trans hc
  refine le_trans (show (2:ℝ)/3 ≤ 1-(1/16+1/4) by norm_num) (Law.prob_bad_union _ hp hq ?_)
  rintro ⟨x,y⟩ hx hy
  have he : scan d r x (f ∘ x) = actualSupport f := not_not.mp hx
  change lookup y (f ∘ y) (scan d r x (f ∘ x)) = f
  rw [he]
  apply lookup_eq (fun _ => rfl) (depends_actualSupport f) (Subset.refl _) (not_not.mp hy)
  rintro ⟨i,j,hij,hm⟩
  exact hij (depends_actualSupport f _ _ hm)

end Juntas.Spectral
