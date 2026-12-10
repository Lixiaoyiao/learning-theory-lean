import LeanPapers.DirectSums.Risk.MarginContraction

/-! Binary covers and their decoding for finite partial multiclass traces. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Relabeling each retained alphabet injectively preserves the dimension control on
every binary coordinate of the encoded partial traces. -/
theorem traceBit_partialVCAtMost {I X Y A : Type*} [Fintype A] [Nonempty A]
    {H : Set (X → Y)} {v d : ℕ} (hv : 0 < v) (hH : natarajanAtMost H v)
    (hd : 8*(v : ℝ)*Real.log (2*(Fintype.card A : ℝ)) ≤ d)
    (x : I → X) (decode : I → A → Y) (hdecode : ∀ i, Function.Injective (decode i))
    (F : Set (I → Option A))
    (hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i a, f i = some a → h (x i) = decode i a)
    (bit : A → Bool) : partialVCAtMost ((fun f i => (f i).map bit) '' F) d := by
  intro m u hu
  let T : Finset (Fin m → A) := Finset.univ.filter (fun g => ∃ h ∈ H, ∀ i, h (x (u i)) = decode (u i) (g i))
  have hT : natarajanAtMost (T : Set (Fin m → A)) v :=
    natarajanAtMost_trace_rename hH (x ∘ u) (decode ∘ u) (fun i => hdecode (u i)) _
      (fun _ hg => (Finset.mem_filter.mp hg).2)
  have hfull (b : Fin m → Bool) : ∃ g ∈ T, ∀ i, bit (g i) = b i := by
    obtain ⟨_, ⟨f, hf, rfl⟩, ht⟩ := hu b
    obtain ⟨h, hh, hfit⟩ := hF f hf
    have hsome (i : Fin m) : ∃ a, f (u i) = some a ∧ bit a = b i := by
      have hi := ht i
      cases hfi : f (u i) with
      | none => simp [hfi] at hi
      | some a => exact ⟨a, rfl, by simpa [hfi] using hi⟩
    choose g hg hbit using hsome
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, fun i => hfit (u i) (g i) (hg i)⟩, hbit⟩
  exact_mod_cast (bit_shattering_card_le hv T hT (fun _ => bit) hfull).trans hd

/-- Hamming distance with each disagreement contributing one. -/
def traceWordDistance {B : Type*} [Fintype B] (f g : B → Bool) : ℝ :=
  ∑ b, error (f b) (g b)

theorem traceWordDistance_comm {B : Type*} [Fintype B] (f g : B → Bool) :
    traceWordDistance f g = traceWordDistance g f := by
  apply Finset.sum_congr rfl
  intro b _
  cases hf : f b <;> cases hg : g b <;> norm_num [error, hf, hg]

theorem traceWordDistance_triangle {B : Type*} [Fintype B] (f g h : B → Bool) :
    traceWordDistance f h ≤ traceWordDistance f g + traceWordDistance g h := by
  unfold traceWordDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  cases hf : f b <;> cases hg : g b <;> cases hh : h b <;> norm_num [error, hf, hg, hh]

def closestTraceCodeword {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (code : A → B → Bool) (word : B → Bool) : A :=
  (Finset.exists_min_image (Finset.univ : Finset A) (fun a => traceWordDistance word (code a)) Finset.univ_nonempty).choose

theorem closestTraceCodeword_min {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (code : A → B → Bool) (word : B → Bool) (a : A) :
    traceWordDistance word (code (closestTraceCodeword code word)) ≤ traceWordDistance word (code a) :=
  (Finset.exists_min_image (Finset.univ : Finset A) (fun a => traceWordDistance word (code a)) Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- A wrongly decoded defined label costs at least half the minimum code distance. -/
theorem closestTraceCodeword_point_error {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (code : A → B → Bool) (dist : ℝ)
    (hsep : ∀ a a', a ≠ a' → dist ≤ traceWordDistance (code a) (code a'))
    (word : B → Bool) (a : Option A) :
    (dist/2) * (a.elim 0 (fun y => error (closestTraceCodeword code word) y)) ≤
      ∑ b, (a.elim 0 (fun y => error (word b) (code y b))) := by
  cases a with
  | none => simp
  | some y =>
    change (dist/2)*error (closestTraceCodeword code word) y ≤ traceWordDistance word (code y)
    by_cases hy : closestTraceCodeword code word = y
    · simpa [error, hy, traceWordDistance] using Finset.sum_nonneg (fun i _ => error_nonneg (word i) (code y i))
    · have hs := hsep (closestTraceCodeword code word) y hy
      have ht := traceWordDistance_triangle (code (closestTraceCodeword code word)) word (code y)
      rw [traceWordDistance_comm (code (closestTraceCodeword code word)) word] at ht
      have hm := closestTraceCodeword_min code word y
      simp only [error, if_neg hy, mul_one]
      linarith

def partialMulticlassLoss {I A : Type*} [Fintype I] (p : Law I) (f : I → Option A) (g : I → A) : ℝ :=
  p.expect fun i => (f i).elim 0 (fun a => error (g i) a)

/-- The product of bit covers decoded by minimum distance is a multiclass cover.
Each bit uses the deterministic partial VC net with the stated dyadic accuracy. -/
theorem exists_multiclass_cover_of_code {I X Y A B : Type*}
    [Fintype I] [Fintype A] [Nonempty A] [Fintype B]
    {H : Set (X → Y)} {v d : ℕ} (hv : 0 < v) (hH : natarajanAtMost H v) (hd : 0 < d)
    (hsize : 8*(v : ℝ)*Real.log (2*(Fintype.card A : ℝ)) ≤ d)
    (x : I → X) (decode : I → A → Y) (hdecode : ∀ i, Function.Injective (decode i))
    (F : Set (I → Option A))
    (hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i a, f i = some a → h (x i) = decode i a)
    (code : A → B → Bool) {dist : ℝ} (hdist : 0 < dist)
    (hsep : ∀ a a', a ≠ a' → dist ≤ traceWordDistance (code a) (code a'))
    (p : Law I) (j : ℕ) :
    ∃ C : Finset (I → A), (C.card : ℝ) ≤ Real.exp ((Fintype.card B : ℝ)*(8192*(d : ℝ)*((j : ℝ)+2)^2)) ∧
      ∀ f ∈ F, ∃ g ∈ C, partialMulticlassLoss p f g ≤ (Fintype.card B : ℝ)*(1/2 : ℝ)^j/(dist/2) := by
  let bit (b : B) (a : A) := code a b
  let Fbit (b : B) := (fun f i => (f i).map (bit b)) '' F
  have hbit (b : B) := exists_partialVC_dyadic_disambiguation hd
    (traceBit_partialVCAtMost hv hH hsize x decode hdecode F hF (bit b)) p j
  choose C hcard hfit using hbit
  let g (c : (b : B) → ↥(C b)) (i : I) := closestTraceCodeword code (fun b => (c b : I → Bool) i)
  let cover : Finset (I → A) := Finset.univ.image g
  refine ⟨cover, ?_, ?_⟩
  · have hcard₀ : cover.card ≤ ∏ b, (C b).card := by
      calc
        _ ≤ Fintype.card ((b : B) → ↥(C b)) := Finset.card_image_le.trans_eq Finset.card_univ
        _ = _ := by simp only [Fintype.card_pi, Fintype.card_coe]
    calc
      (cover.card : ℝ) ≤ ∏ b, ((C b).card : ℝ) := by exact_mod_cast hcard₀
      _ ≤ ∏ _b : B, Real.exp (8192*(d : ℝ)*((j : ℝ)+2)^2) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun b _ => hcard b)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  · intro f hf
    have hfit' (b : B) : ∃ q : ↥(C b), partialPopulationLoss p (fun i => (f i).map (bit b)) q ≤ (1/2 : ℝ)^j := by
      obtain ⟨q, hq, hgood⟩ := hfit b _ ⟨f, hf, rfl⟩
      exact ⟨⟨q, hq⟩, hgood⟩
    choose c hc using hfit'
    refine ⟨g c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    apply (le_div_iff₀ (half_pos hdist)).2
    rw [mul_comm]
    calc
      (dist/2)*partialMulticlassLoss p f (g c) =
          p.expect (fun i => (dist/2)*((f i).elim 0 (fun a => error (g c i) a))) := by
        rw [Law.expect_mul_left, partialMulticlassLoss]
      _ ≤ p.expect (fun i => ∑ b, (f i).elim 0 (fun a => error ((c b : I → Bool) i) (code a b))) :=
        p.expect_mono (fun i => closestTraceCodeword_point_error code dist hsep _ (f i))
      _ = ∑ b, partialPopulationLoss p (fun i => (f i).map (bit b)) (c b) := by
        unfold partialPopulationLoss partialPointError Law.expect
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro i _
        cases f i <;> rfl
      _ ≤ ∑ _b : B, (1/2 : ℝ)^j := Finset.sum_le_sum (fun b _ => hc b)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end LeanPapers.DirectSums.Risk
