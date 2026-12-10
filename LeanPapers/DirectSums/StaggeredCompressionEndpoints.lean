import LeanPapers.DirectSums.MatchingStaggeredCompression
import LeanPapers.DirectSums.PACWidthSeed

/-! The matched staggered cover examples have PAC width one, so their
compression endpoints persist under free completion. -/

namespace LeanPapers.DirectSums.Lists

noncomputable section

open DS Staggered

private theorem unary_cover_card_bound {X Y : Type} {F : PartialClass X Y}
    {n c : ℕ} (h : HasDefinedCube F 1 n)
    (hcov : ∀ S : Finset X, S.card = n → LocalCover F S 1 c) : 2^n ≤ c := by
  classical
  obtain ⟨x,W,hW,hrep⟩ := h
  let S := Finset.univ.map x
  obtain ⟨L,hL,hwidth,hfit⟩ := hcov S (by simp [S])
  have row (w : ↥W) : ∃ t : ↥L, ∀ i, w.val i ∈ t.val (x i) := by
    obtain ⟨f,hf,hfW⟩ := hrep _ w.property
    obtain ⟨t,ht,hT⟩ := hfit f hf
    exact ⟨⟨t,ht⟩,fun i => hT _ (Finset.mem_map_of_mem _ (Finset.mem_univ _)) _ (hfW i)⟩
  choose table htable using row
  have hinj : Function.Injective table := by
    intro u v h
    apply Subtype.ext
    funext i
    have hc := hwidth (table u).val (table u).property (x i)
      (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    exact (Finset.card_le_one.mp hc) _ (htable u i) _ (h.symm ▸ htable v i)
  have hc := Fintype.card_le_of_injective table hinj
  exact hW.two_pow_le_card.trans ((by simpa using hc : W.card ≤ L.card).trans hL)

private theorem threshold_for_power (k : ℕ) : ∃ n, 0 < n ∧ (2*n)^k < 2^n := by
  let n := 2^(2*(k+1))
  have hn : 0 < n := pow_pos (by decide) _
  refine ⟨n,hn,?_⟩
  have he : (2*(k+1)+1)*k < n := by
    apply lt_of_lt_of_le _ (Nat.two_mul_sq_add_one_le_two_pow_two_mul (k+1))
    nlinarith
  have hEq : (2*n)^k = 2^((2*(k+1)+1)*k) := by
    calc
      _ = (2^(2*(k+1)+1))^k := by
        congr 1
        exact (mul_comm _ _).trans (pow_succ 2 (2*(k+1))).symm
      _ = _ := (pow_mul _ _ _).symm
  rw [hEq]
  exact Nat.pow_lt_pow_right (by decide) he

private theorem cube_in_stage {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (B : Sequence A r w) (side : Bool) {n : ℕ} (hn : 0 < n)
    (h : HasDefinedCube (margin B side) 1 n) :
    ∃ d, HasDefinedCube ((B.stage d).H side) 1 n := by
  change HasDefinedCube
    {g | ∃ j, ∃ f ∈ (B.stage j).H side, g = fun x : StageInput B =>
      if h : x.1 = j then f (cast (congrArg (fun d => (B.stage d).X) h) x.2) else none} 1 n at h
  obtain ⟨x,W,hW,hfit⟩ := h
  have hStage {j : ℕ} {f : (B.stage j).X → Option (Fin (A side))}
      {z : StageInput B} {y : Fin (A side)}
      (he : (if h : z.1 = j then f (cast (congrArg (fun d => (B.stage d).X) h) z.2) else none)
        = some y) : z.1 = j := by
    by_contra h
    simp [h] at he
  obtain ⟨r,hr⟩ := hW.nonempty
  obtain ⟨_,⟨j,f,hf,rfl⟩,hreal⟩ := hfit r hr
  have hj (i : Fin n) : (x i).1 = j := hStage (hreal i)
  let localPoint (i : Fin n) := cast (congrArg (fun d => (B.stage d).X) (hj i)) (x i).2
  have rebuild (p : StageInput B) (h : p.1 = j) :
      (⟨j,cast (congrArg (fun d => (B.stage d).X) h) p.2⟩ : StageInput B) = p := by
    rcases p with ⟨i,p⟩
    change i = j at h
    subst i
    rfl
  have hEq (i : Fin n) : (⟨j,localPoint i⟩ : StageInput B) = x i := rebuild _ (hj i)
  have inj : Function.Injective localPoint := by
    intro i k he
    apply x.injective
    rw [← hEq i,← hEq k,he]
  refine ⟨j,⟨localPoint,inj⟩,W,hW,fun y hy => ?_⟩
  obtain ⟨_,⟨i,g,hg,rfl⟩,hG⟩ := hfit y hy
  let idx : Fin n := ⟨0,hn⟩
  have hi : i = j := (hStage (hG idx)).symm.trans (hj idx)
  subst i
  exact ⟨g,hg,fun q => by simpa only [dif_pos (hj q)] using hG q⟩

theorem staggered_pacListLearnable_one {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (B : Sequence A r w) (side : Bool) : PACListLearnable (margin B side) 1 := by
  obtain ⟨n,hn,hCount⟩ := threshold_for_power (r+1)
  let width (d : ℕ) := @Fintype.card (B.stage d).X (B.stage d).finiteX
  let bound := max n ((Finset.range n).sup width)
  have hlate (d : ℕ) : d ≤ (B.stage d).threshold := by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih => rw [B.cutoff_succ]; omega
  apply (pacListLearnable_iff_definedAtMost Nat.one_pos).mpr
  refine ⟨bound,fun m hCube => ?_⟩
  by_contra! hBig
  obtain ⟨d,hd⟩ := cube_in_stage B side (by dsimp [bound] at hBig; omega) hCube
  by_cases hdn : n ≤ d
  · have hDn := hd.lowerLength ((le_max_left _ _).trans hBig.le)
    have hFalse := unary_cover_card_bound hDn (c := (2*n)^(r+1))
      (fun S hS => by
        have hnS : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hn)
        rw [← hS] at hdn ⊢
        exact (B.stage d).short side S (hdn.trans (hlate d)) hnS)
    exact (not_le_of_gt hCount) hFalse
  · obtain ⟨x,_,_,_⟩ := hd
    letI := (B.stage d).finiteX
    have hm : m ≤ width d := by simpa [width] using Fintype.card_le_of_injective x x.injective
    have hout := hm.trans ((Finset.le_sup (f := width) (Finset.mem_range.mpr (by omega : d < n))).trans
      (le_max_right n _))
    exact (not_le_of_gt hBig) hout

private theorem countable_staggered_margin {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (B : Sequence A r w) (side : Bool) : (margin B side).Countable := by
  classical
  let tag (d : ℕ) (f : (B.stage d).X → Option (Fin (A side))) (x : StageInput B) :=
    if h : x.1 = d then f (cast (congrArg (fun j => (B.stage j).X) h) x.2) else none
  have he : margin B side = ⋃ d, tag d '' (B.stage d).H side := by
    ext g
    change (∃ d, ∃ f ∈ (B.stage d).H side, g = tag d f) ↔ _
    simp [eq_comm]
  rw [he]
  apply Set.countable_iUnion
  intro d
  letI := (B.stage d).finiteX
  exact (Set.to_countable _).image _

/-- Every admissible cover-spectrum value is also attained as a
compression width of total factors with matching marginal compression
widths and PAC width one. -/
theorem exists_total_pac_one_compression_at_cover_width {a b u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hua : u ≤ a) (hvb : v ≤ b)
    (hmax : max a b ≤ u*v) :
    ∃ (X Y Z : Type) (F : PartialClass X Y) (G : PartialClass X Z),
      Countable X ∧ Countable Y ∧ Countable Z ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ x, ∃ z, g x = some z) ∧
      pacListWidth F = 1 ∧ pacListWidth G = 1 ∧ ExactCompression F a ∧ ExactCompression G b ∧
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
  have hF : ExactCompression F a :=
    ⟨hu.trans_le hua,by simpa using compressible_full_alphabet F,fun k _ h => le_of_not_gt
      (fun hh => margin_lower B false hbF k hh h.polynomialCover)⟩
  have hG : ExactCompression G b :=
    ⟨hv.trans_le hvb,by simpa using compressible_full_alphabet G,fun k _ h => le_of_not_gt
      (fun hh => margin_lower B true hbG k hh h.polynomialCover)⟩
  have hP : ExactCompression (product F G) (u*v) :=
    ⟨Nat.mul_pos hu hv,hp,fun k _ h => le_of_not_gt
      (fun hh => product_lower B hu hv hSync k hh h.polynomialCover)⟩
  obtain ⟨f,hf,x,y,hfy⟩ := nondegenerate_margin B false
  obtain ⟨g,hg,z,v',hgz⟩ := nondegenerate_margin B true
  have hTransfer {k : ℕ} :
      Compressible (product (freeCompletion F) (freeCompletion G)) k ↔
      Compressible (product F G) k :=
    compressible_freeCompletion_product_iff hf hg hfy hgz
  letI (d : ℕ) : Fintype (B.stage d).X := (B.stage d).finiteX
  letI := (countable_staggered_margin B false).to_subtype
  letI := (countable_staggered_margin B true).to_subtype
  have kOne (side : Bool) : pacListWidth (freeCompletion (margin B side)) = 1 := by
    rw [pacListWidth_freeCompletion]
    simpa only [Nat.cast_one] using
      (pacListWidth_eq_of_exact ⟨Nat.one_pos,staggered_pacListLearnable_one B side,
        fun j hj hlt => by omega⟩)
  refine ⟨StageInput B,CompletionLabel F,CompletionLabel G,freeCompletion F,freeCompletion G,
    inferInstance,inferInstance,inferInstance,?_,?_,kOne false,kOne true,
    exactCompression_freeCompletion_iff.mpr hF,exactCompression_freeCompletion_iff.mpr hG,
    hP.1,hTransfer.mpr hP.2.1,fun j hj hB => hP.2.2 j hj (hTransfer.mp hB)⟩
  · rintro _ ⟨f,rfl⟩ x
    exact ⟨completeValue f x,rfl⟩
  · rintro _ ⟨g,rfl⟩ x
    exact ⟨completeValue g x,rfl⟩

/-- Both universal compression endpoints are attained by total classes
on countable discrete domains and alphabets with individual PAC width one. -/
theorem exists_compression_endpoints_pac_one {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (endpoint : c = max a b ∨ c = a*b) :
    ∃ (X Y Z : Type) (F : PartialClass X Y) (G : PartialClass X Z),
      Countable X ∧ Countable Y ∧ Countable Z ∧
      (∀ f ∈ F, ∀ x, ∃ y, f x = some y) ∧ (∀ g ∈ G, ∀ x, ∃ z, g x = some z) ∧
      pacListWidth F = 1 ∧ pacListWidth G = 1 ∧ ExactCompression F a ∧ ExactCompression G b ∧
      ExactCompression (product F G) c := by
  rcases endpoint with rfl | rfl
  · rcases le_total b a with h | h
    · rw [max_eq_left h]
      exact (by simpa only [Nat.mul_one] using (exists_total_pac_one_compression_at_cover_width
        (a := a) (b := b) ha Nat.one_pos le_rfl hb (by rw [Nat.mul_one,max_eq_left h])))
    · rw [max_eq_right h]
      exact (by simpa only [Nat.one_mul] using (exists_total_pac_one_compression_at_cover_width
        (a := a) (b := b) Nat.one_pos hb ha le_rfl (by rw [Nat.one_mul,max_eq_right h])))
  · exact exists_total_pac_one_compression_at_cover_width ha hb le_rfl le_rfl
      (max_le (by simpa using Nat.mul_le_mul_left a hb) (by simpa using Nat.mul_le_mul_right b ha))

end

end LeanPapers.DirectSums.Lists
