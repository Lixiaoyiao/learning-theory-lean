import LeanPapers.DirectSums.LocalProfile
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi

/-! Cartesian shattering and the full-alphabet sharp-width examples. -/

namespace LeanPapers.DirectSums.Lists

open Filter
open scoped BigOperators Topology

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type z}

/-- Every prescribed combination of `a` labels per point is realized. -/
def CartesianShatters (F : PartialClass X Y) (a n : ℕ) : Prop :=
  ∃ (x : Fin n ↪ X) (label : Fin n → (Fin a ↪ Y)), ∀ word : Fin n → Fin a,
    ∃ f ∈ F, ∀ i, f (x i) = some (label i (word i))

/-- Aligning the input points of two Cartesian witnesses multiplies the arities. -/
theorem CartesianShatters.align {F : PartialClass X Y} {G : PartialClass Z V} {a b n : ℕ}
    (hF : CartesianShatters F a n) (hG : CartesianShatters G b n) :
    CartesianShatters (product F G) (a*b) n := by
  obtain ⟨x,L,hL⟩ := hF
  obtain ⟨z,R,hR⟩ := hG
  let e : Fin (a*b) ≃ Fin a × Fin b :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let label (i : Fin n) : Fin (a*b) ↪ Y × V := e.toEmbedding.trans ((L i).prodMap (R i))
  refine ⟨⟨fun i => (x i,z i),fun _ _ h => x.injective (congrArg Prod.fst h)⟩,label,?_⟩
  intro word
  obtain ⟨f,hf,hfL⟩ := hL (fun i => (e (word i)).1)
  obtain ⟨g,hg,hgR⟩ := hR (fun i => (e (word i)).2)
  refine ⟨fun p : X × Z => pairLabels (f p.1) (g p.2),⟨f,hf,g,hg,rfl⟩,?_⟩
  intro i
  change pairLabels (f (x i)) (g (z i)) = some (L i (e (word i)).1,R i (e (word i)).2)
  simp [pairLabels,hfL,hgR]

private theorem menu_count {a n k : ℕ} (x : Fin n ↪ X)
    (L : Fin n → Fin a ↪ Y) (table : X → Finset Y) (h : ∀ i, (table (x i)).card ≤ k)
    {words : Finset (Fin n → Fin a)} (hwords : ∀ word ∈ words, ∀ i, L i (word i) ∈ table (x i)) :
    words.card ≤ k^n := by
  classical
  let allow (i : Fin n) := Finset.univ.filter (fun y => L i y ∈ table (x i))
  have hallow (i : Fin n) : (allow i).card ≤ k :=
    (Finset.card_le_card_of_injOn (L i) (fun _ ha => (Finset.mem_filter.mp ha).2) (L i).injective.injOn)
      |>.trans (h i)
  let e (i : Fin n) : ↥(allow i) ↪ Fin k :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (allow i))).toEmbedding.trans
      ⟨Fin.castLE (hallow i), Fin.castLE_injective _⟩
  let wordEmbedding (p : ↥words) (i : Fin n) := e i
    ⟨p.val i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwords p.val p.2 i⟩⟩
  have hinj : Function.Injective wordEmbedding := by
    intro s t heq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((e i).injective (congrFun heq i))
  have hs := Fintype.card_le_of_injective wordEmbedding hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hs

/-- A width-`k` table covers at most `k^n` words of an `a`-ary witness. -/
theorem cardinal_bound_of_cartesianShatters {F : PartialClass X Y} {a n k c : ℕ}
    {x : Fin n ↪ X} {L : Fin n → Fin a ↪ Y}
    (hSh : ∀ word : Fin n → Fin a, ∃ f ∈ F, ∀ i, f (x i) = some (L i (word i)))
    (hCov : LocalCover F ((Finset.univ : Finset (Fin n)).map x) k c) :
    a^n ≤ c*k^n := by
  classical
  obtain ⟨tables,hCount,hWidth,hFit⟩ := hCov
  let good (table : X → Finset Y) : Finset (Fin n → Fin a) :=
    Finset.univ.filter (fun word => ∀ i, L i (word i) ∈ table (x i))
  have hx (i : Fin n) : x i ∈ (Finset.univ : Finset (Fin n)).map x :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have allCovered : (Finset.univ : Finset (Fin n → Fin a)) ⊆ tables.biUnion good := by
    intro word _
    obtain ⟨f,hf,hfSh⟩ := hSh word
    obtain ⟨T,hT,hTf⟩ := hFit f hf
    refine Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun i => hTf (x i) (hx i) (L i (word i)) (hfSh i)
  calc
    a^n = (Finset.univ : Finset (Fin n → Fin a)).card := by simp
    _ ≤ (tables.biUnion good).card := Finset.card_le_card allCovered
    _ ≤ ∑ L ∈ tables, (good L).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ tables, k^n :=
      Finset.sum_le_sum fun T hT => menu_count x L T (fun i => hWidth T hT (x i) (hx i))
        (fun _ hw => (Finset.mem_filter.mp hw).2)
    _ = tables.card*k^n := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ c*k^n := Nat.mul_le_mul_right _ hCount

theorem no_polynomial_ratio {a k c d : ℕ} (hka : k < a)
    (hBound : ∀ n : ℕ, a^n ≤ c*(n+1)^d*k^n) : False := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hr0 : 0 ≤ (k:ℝ)/a := div_nonneg (Nat.cast_nonneg _) ha.le
  have hr1 : (k:ℝ)/a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hka)
  have hm := tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1
  have hlim : Tendsto (fun n : ℕ => ((c:ℝ)*2^d)*((n:ℝ)^d*((k:ℝ)/a)^n)) atTop (𝓝 0) := by
    simpa using hm.const_mul ((c:ℝ)*2^d)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))
  let n := max 1 N
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from le_max_left _ _)
  have hN' : N ≤ n := le_max_right _ _
  have hlt := hN n hN'
  have hlower : (1:ℝ) ≤ (c:ℝ)*((n:ℝ)+1)^d*((k:ℝ)/a)^n := by
    have hcast : (a:ℝ)^n ≤ (c:ℝ)*((n:ℝ)+1)^d*(k:ℝ)^n := by exact_mod_cast hBound n
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos ha n)).mpr
    simpa using hcast
  have hup : (c:ℝ)*((n:ℝ)+1)^d*((k:ℝ)/a)^n ≤ ((c:ℝ)*2^d)*((n:ℝ)^d*((k:ℝ)/a)^n) := by
    have hpow : ((n:ℝ)+1)^d ≤ (2*(n:ℝ))^d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hpow
    calc
      _ ≤ (c:ℝ)*(2^d*(n:ℝ)^d)*((k:ℝ)/a)^n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (pow_nonneg hr0 _)
      _ = _ := by ring
  exact (not_lt_of_ge (hlower.trans hup)) hlt

theorem PolynomialCover.width_ge_of_cartesianShatters {F : PartialClass X Y} {a k : ℕ}
    (h : PolynomialCover F k) (hSh : ∀ n, CartesianShatters F a n) : a ≤ k := by
  by_contra! hka
  obtain ⟨c,d,h⟩ := h
  apply no_polynomial_ratio hka (c := c) (d := d)
  intro n
  obtain ⟨x,L,hpattern⟩ := hSh n
  have hle := cardinal_bound_of_cartesianShatters hpattern (h ((Finset.univ : Finset (Fin n)).map x))
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using hle

theorem compressible_full_alphabet (F : PartialClass X Y) [Fintype Y] :
    Compressible F (Fintype.card Y) := by
  refine ⟨⟨0,Unit,inferInstance,fun _ _ _ => Finset.univ,fun _ _ _ => le_rfl,?_⟩⟩
  intro S _
  exact ⟨[],(),le_rfl,by simp,fun _ _ => Finset.mem_univ _⟩

theorem exactWidths_of_cartesianShatters [Fintype Y] {F : PartialClass X Y} {a : ℕ}
    (ha : 0 < a) (hcard : Fintype.card Y = a) (hSh : ∀ n, CartesianShatters F a n) :
    ExactPolynomialCover F a ∧ ExactCompression F a := by
  have hB : Compressible F a := hcard ▸ compressible_full_alphabet F
  exact ⟨⟨ha,hB.polynomialCover,fun _ _ h => h.width_ge_of_cartesianShatters hSh⟩,
    ⟨ha,hB,fun _ _ h => h.polynomialCover.width_ge_of_cartesianShatters hSh⟩⟩

/-- The class of all total functions on a countably infinite domain over a
fixed finite alphabet, represented in the partial-class interface. -/
def fullAlphabet (a : ℕ) : PartialClass ℕ (Fin a) :=
  {f | ∃ g : ℕ → Fin a, f = fun n => some (g n)}

theorem fullAlphabet_shatters {a : ℕ} (ha : 0 < a) (n : ℕ) : CartesianShatters (fullAlphabet a) a n := by
  refine ⟨⟨Fin.val,Fin.val_injective⟩,fun _ => Function.Embedding.refl _,?_⟩
  intro w
  let g (i : ℕ) : Fin a := if h : i < n then w ⟨i,h⟩ else ⟨0,ha⟩
  refine ⟨fun i => some (g i),⟨g,rfl⟩,?_⟩
  intro i
  change some (g i.val) = some (w i)
  simp [g,i.isLt]

theorem fullAlphabet_exact {a : ℕ} (ha : 0 < a) :
    ExactPolynomialCover (fullAlphabet a) a ∧ ExactCompression (fullAlphabet a) a :=
  exactWidths_of_cartesianShatters ha (Fintype.card_fin a) (fullAlphabet_shatters ha)

/-- Full finite alphabets attain the multiplicative endpoint of both cover
and compression width for all positive marginal widths. -/
theorem fullAlphabet_product_exact {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ExactPolynomialCover (product (fullAlphabet a) (fullAlphabet b)) (a*b) ∧
      ExactCompression (product (fullAlphabet a) (fullAlphabet b)) (a*b) :=
  exactWidths_of_cartesianShatters (Nat.mul_pos ha hb) (by simp)
    (fun n => (fullAlphabet_shatters ha n).align (fullAlphabet_shatters hb n))

end LeanPapers.DirectSums.Lists
