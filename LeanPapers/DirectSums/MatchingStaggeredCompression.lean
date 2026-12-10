import LeanPapers.DirectSums.StaggeredLocalCover
import LeanPapers.DirectSums.RoutedProductCompression

/-! Matching compression in the staggered and synchronized cover spectrum. -/

namespace LeanPapers.DirectSums.Lists

open Staggered

noncomputable section

private structure RoutedCover (A : Bool → ℕ) (r : ℕ) (w : Bool → ℕ) (p : ℕ) where
  cover : CoverBlock A r w p
  router : ∀ side, BlockRouter (cover.H side) (r+1) (cover.threshold+1) (w side)

private theorem exists_routedCover {A w : Bool → ℕ} (r T p : ℕ)
    (hpos : ∀ side, 0 < w side) (hA : ∀ side, w side ≤ A side)
    (hpow : ∀ side, w side ≤ 2^(r+1)) :
    Nonempty {B : RoutedCover A r w p // B.cover.threshold = T} := by
  obtain ⟨X,hX,F,predict,color,hF,hShort,hHard,hRoute⟩ :=
    DelayedBinary.exists_colored_delayed_binary T ((r+1)*p+r) (T+1) (Nat.succ_pos _)
  letI := hX
  have hr (side : Bool) := delayed_power_relabel_with_encoder (k := w side) (a := A side)
    (r := r) (p := p) hF hShort hHard (hpos side) (hA side) (hpow side)
  choose G hG hFull hS hHard' enc L hEq hSize hEnc using hr
  let block : CoverBlock A r w p := ⟨T,PowerSpace X r,inferInstance,G,hG,hFull,hS,hHard'⟩
  refine ⟨⟨⟨block,fun side => ?_⟩,rfl⟩⟩
  change BlockRouter (G side) (r+1) (T+1) (w side)
  rw [hEq side]
  exact BlockRouter.of_binary_power predict color (enc side) (L side) (hSize side) (hEnc side) hRoute

def makeRoutedSequence {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (hpos : ∀ d side, 0 < w d side) (hA : ∀ d side, w d side ≤ A side)
    (hpow : ∀ d side, w d side ≤ 2^(r+1)) :
    Σ B : Sequence A r w,
      ∀ d side, BlockRouter ((B.stage d).H side) (r+1) ((B.stage d).threshold+1) (w d side) := by
  let stageFor (d : ℕ) (T : ℕ) :=
    Classical.choice (exists_routedCover r T d (hpos d) (hA d) (hpow d))
  let stageAt : (d : ℕ) → RoutedCover A r (w d) d :=
    Nat.rec (motive := fun d => RoutedCover A r (w d) d) (stageFor 0 0).val
      (fun d prev => (stageFor (d+1) (prev.cover.threshold + budget prev.cover + 1)).val)
  refine ⟨⟨fun d => (stageAt d).cover,(stageFor 0 0).property,fun d => ?_⟩,
    fun d => (stageAt d).router⟩
  exact (stageFor (d+1) ((stageAt d).cover.threshold + budget (stageAt d).cover + 1)).property

def buildNetwork {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ} (B : Sequence A r w)
    (routes : ∀ d side, BlockRouter ((B.stage d).H side) (r+1)
      ((B.stage d).threshold+1) (w d side)) :
    RoutedProduct.Network A (r+1) := by
  refine ⟨fun d => (B.stage d).X,fun d => (B.stage d).finiteX,fun d => (B.stage d).H,w,
    fun d => (B.stage d).threshold+1,routes,fun i j hij side => ?_⟩
  have hStep (d : ℕ) : (B.stage d).threshold < (B.stage (d+1)).threshold := by
    rw [B.cutoff_succ]
    omega
  have hMon : Monotone (fun d => (B.stage d).threshold) := (strictMono_nat_of_lt_succ hStep).monotone
  have hcard : @RoutedProduct.functionCount (B.stage i).X (A side) (B.stage i).finiteX ≤
      budget (B.stage i) := by
    unfold RoutedProduct.functionCount budget
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hBound : budget (B.stage i) ≤ (B.stage (i+1)).threshold := by
    rw [B.cutoff_succ]
    omega
  exact hcard.trans (hBound.trans ((hMon hij).trans (Nat.le_succ _)))

theorem compressible_staggered {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (B : Sequence A r w) (routes : ∀ d side, BlockRouter ((B.stage d).H side) (r+1)
      ((B.stage d).threshold+1) (w d side))
    {C : ℕ} (hA : ∀ side, A side ≤ C) (hW : ∀ d, w d false * w d true ≤ C) :
    Compressible (product (margin B false) (margin B true)) C := by
  exact RoutedProduct.compressible (buildNetwork B routes) hA hW

/-- The examples realizing every local-cover width in the spectrum can
have the same compression widths, on both margins and their product. -/
theorem exists_matching_localCover_compression {a b u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hua : u ≤ a) (hvb : v ≤ b) (hmax : max a b ≤ u*v) :
    ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Nondegenerate F ∧ Nondegenerate G ∧ ExactPolynomialCover F a ∧ ExactPolynomialCover G b ∧
      ExactPolynomialCover (product F G) (u*v) ∧ ExactCompression F a ∧ ExactCompression G b ∧
      ExactCompression (product F G) (u*v) := by
  classical
  let r := max a b
  let A (side : Bool) := if side then b else a
  let w := widthSchedule a b u v
  have hwA (d : ℕ) (side : Bool) : w d side ≤ A side := by
    cases side <;> simp only [w,widthSchedule,A,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hPos (d : ℕ) (side : Bool) : 0 < w d side := by
    cases side <;> simp only [w,widthSchedule,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hpow (d : ℕ) (side : Bool) : w d side ≤ 2^(r+1) := by
    have he : A side ≤ r := by cases side <;> simp [A,r]
    exact ((hwA d side).trans he).trans
      (Nat.le_of_lt ((Nat.lt_succ_self r).trans (Nat.lt_pow_self (by decide : 1 < 2))))
  obtain ⟨B,routers⟩ := makeRoutedSequence (r := r) hPos hwA hpow
  let F := margin B false
  let G := margin B true
  have hbF (n : ℕ) : ∃ j ≥ n, a ≤ w j false :=
    ⟨3*n,by omega,by simp [w,widthSchedule]⟩
  have hbG (n : ℕ) : ∃ j ≥ n, b ≤ w j true :=
    ⟨3*n+1,by omega,by
      have he : (3*n+1)%3 = 1 := by omega
      simp [w,widthSchedule,he]⟩
  have hSync (n : ℕ) : ∃ j ≥ n, u ≤ w j false ∧ v ≤ w j true :=
    ⟨3*n+2,by omega,by
      have he : (3*n+2)%3 = 2 := by omega
      simp [w,widthSchedule,he]⟩
  have hf : Compressible F a := by simpa using compressible_full_alphabet F
  have hg : Compressible G b := by simpa using compressible_full_alphabet G
  have hCap (d : ℕ) : w d false*w d true ≤ u*v := by
    have ha : a ≤ u*v := (le_max_left _ _).trans hmax
    have hb : b ≤ u*v := (le_max_right _ _).trans hmax
    unfold w widthSchedule
    by_cases h₀ : d%3 = 0
    · simp [h₀,ha]
    · by_cases h₁ : d%3 = 1
      · simp [h₁,hb]
      · simp [h₀,h₁]
  have hA (side : Bool) : A side ≤ u*v := by
    cases side
    · exact (le_max_left _ _).trans hmax
    · exact (le_max_right _ _).trans hmax
  have hp : Compressible (product F G) (u*v) := compressible_staggered B routers hA hCap
  have hF : ExactPolynomialCover F a :=
    ⟨hu.trans_le hua,hf.polynomialCover,fun k _ hc => le_of_not_gt
      (fun hh => margin_lower B false hbF k hh hc)⟩
  have hG : ExactPolynomialCover G b :=
    ⟨hv.trans_le hvb,hg.polynomialCover,fun k _ hc => le_of_not_gt
      (fun hh => margin_lower B true hbG k hh hc)⟩
  have hP : ExactPolynomialCover (product F G) (u*v) :=
    ⟨Nat.mul_pos hu hv,hp.polynomialCover,fun k _ hc => le_of_not_gt
      (fun hh => product_lower B hu hv hSync k hh hc)⟩
  exact ⟨StageInput B,F,G,nondegenerate_margin B false,nondegenerate_margin B true,hF,hG,hP,
    ⟨hF.1,hf,fun k hk h => hF.2.2 k hk h.polynomialCover⟩,
    ⟨hG.1,hg,fun k hk h => hG.2.2 k hk h.polynomialCover⟩,
    ⟨hP.1,hp,fun k hk h => hP.2.2 k hk h.polynomialCover⟩⟩

/-- The local-cover spectrum is unchanged when the examples are
required to match compression and local cover in all three classes. -/
theorem matching_localCover_compression_spectrum_iff {a b c : ℕ} :
    (∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Nondegenerate F ∧ Nondegenerate G ∧ ExactPolynomialCover F a ∧ ExactPolynomialCover G b ∧
      ExactPolynomialCover (product F G) c ∧ ExactCompression F a ∧ ExactCompression G b ∧
      ExactCompression (product F G) c) ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ a ∧ v ≤ b ∧ max a b ≤ c ∧ c = u*v := by
  constructor
  · rintro ⟨_,F,G,hFn,hGn,hF,hG,hP,_,_,_⟩
    exact local_spectrum_necessary hFn hGn hF hG hP
  · rintro ⟨u,v,hu,hv,hua,hvb,hmax,rfl⟩
    exact exists_matching_localCover_compression hu hv hua hvb hmax

end

end LeanPapers.DirectSums.Lists
