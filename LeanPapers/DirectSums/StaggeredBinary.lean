import LeanPapers.DirectSums.RandomDelayedBinary

/-! Staggered binary local covers. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators

noncomputable section

private structure BinaryStage where
  threshold : ℕ
  X : Type
  finiteX : Fintype X
  H : PartialClass X Bool
  nondegenerate : Nondegenerate H
  short : ∀ S : Finset X, S.card ≤ threshold → S.Nonempty → LocalCover H S 1 (2*S.card)
private def BinaryStage.obstruction (B : BinaryStage) (p : ℕ) : Prop :=
  ¬LocalCover B.H (@Finset.univ B.X B.finiteX) 1 ((@Fintype.card B.X B.finiteX+1)^p)

private theorem exists_stage (T p : ℕ) : Nonempty {B : BinaryStage // B.threshold = T ∧ B.obstruction p} := by
  classical
  obtain ⟨X,hX,F,hFn,hShort,hBad⟩ := DelayedBinary.exists_delayed_binary T p
  exact ⟨⟨⟨T,X,hX,F,hFn,hShort⟩,rfl,hBad⟩⟩

private noncomputable def buildStage (T p : ℕ) : {B : BinaryStage // B.threshold = T ∧ B.obstruction p} :=
  Classical.choice (exists_stage T p)

private noncomputable def budget (B : BinaryStage) : ℕ := by
  classical
  letI := B.finiteX
  exact Fintype.card (B.X → Option Bool)

private noncomputable def stages : (d : ℕ) → {B : BinaryStage // B.obstruction d}
  | 0 => ⟨(buildStage 0 0).val,(buildStage 0 0).property.2⟩
  | d+1 =>
    let B := (stages d).val
    let C := buildStage (B.threshold + budget B + 1) (d+1)
    ⟨C.val,C.property.2⟩

private abbrev stage (d : ℕ) := (stages d).val
private abbrev cutoff (d : ℕ) := (stage d).threshold
private abbrev StageInput := Σ d : ℕ, (stage d).X

private theorem cutoff_zero : cutoff 0 = 0 := (buildStage 0 0).property.1

private theorem cutoff_succ (d : ℕ) : cutoff (d+1) = cutoff d + budget (stage d) + 1 :=
  (buildStage (cutoff d + budget (stage d) + 1) (d+1)).property.1

private theorem cutoff_strict : StrictMono cutoff := strictMono_nat_of_lt_succ
  (fun d => by rw [cutoff_succ]; omega)

private theorem index_le_cutoff (d : ℕ) : d ≤ cutoff d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => rw [cutoff_succ]; omega

private theorem earlier_budget (d : ℕ) : ∑ j ∈ Finset.range d, budget (stage j) ≤ cutoff d := by
  induction d with
  | zero => simp [cutoff_zero]
  | succ d ih =>
    rw [Finset.sum_range_succ,cutoff_succ]
    omega

private def coord (i : ℕ) (x : StageInput) (h : x.1 = i) : (stage i).X :=
  cast (congrArg (fun d => (stage d).X) h) x.2

private def liftStage {A : Type} (i : ℕ) (default : A) (f : (stage i).X → A)
    (x : StageInput) : A :=
  if h : x.1 = i then f (coord i x h) else default

private theorem liftStage_same {A : Type} (i : ℕ) (d : A) (f : (stage i).X → A) (x : (stage i).X) :
    liftStage i d f ⟨i,x⟩ = f x := by unfold liftStage coord; rw [dif_pos rfl]; rfl

private theorem stage_coord (i : ℕ) (x : StageInput) (h : x.1 = i) :
    (⟨i,coord i x h⟩ : StageInput) = x := by
  obtain ⟨j,y⟩ := x
  change j = i at h
  subst j
  rfl

private def constantFalse (X : Type) : PartialClass X Bool := {fun _ => some false}

private def marginalBlock (side : ℕ) (i : ℕ) : PartialClass (stage i).X Bool :=
  if i % 2 = side then (stage i).H else constantFalse _

private def margin (side : ℕ) : PartialClass StageInput Bool :=
  {f | ∃ i, ∃ g ∈ marginalBlock side i, f = liftStage i none g}

private theorem nondegenerate_margin (side : ℕ) (h : side < 2) : Nondegenerate (margin side) := by
  obtain ⟨f,hf,x,y,hy⟩ := (stage side).nondegenerate
  have hf' : f ∈ marginalBlock side side := by simpa [marginalBlock,Nat.mod_eq_of_lt h] using hf
  exact ⟨_,⟨side,f,hf',rfl⟩,⟨side,x⟩,y,(liftStage_same _ _ _ _).trans hy⟩

private theorem all_alphabet_cover {X Y : Type} [Fintype Y] (F : PartialClass X Y) (S : Finset X) :
    LocalCover F S (Fintype.card Y) 1 := by
  classical
  refine ⟨{fun _ => Finset.univ},by simp,?_,?_⟩
  · intro L hL x hx
    obtain rfl := Finset.mem_singleton.mp hL
    simp
  · exact fun _ _ => ⟨fun _ => Finset.univ,by simp,by simp⟩

private theorem constantFalse_cover (X : Type) (S : Finset X) :
    LocalCover (constantFalse X) S 1 1 := by
  classical
  refine ⟨{fun _ => {false}},by simp,?_,?_⟩
  · intro t ht _ _
    obtain rfl := Finset.mem_singleton.mp ht
    simp
  · intro _ hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨fun _ => {false},by simp,by simp⟩

private theorem enumerate_block (i side : ℕ) (S : Finset (stage i).X) :
    LocalCover (marginalBlock side i) S 1 (budget (stage i)) := by
  classical
  letI := (stage i).finiteX
  let menu (f : (stage i).X → Option Bool) (x : (stage i).X) : Finset Bool :=
    (f x).elim ∅ (fun y => {y})
  refine ⟨Finset.univ.image menu,Finset.card_image_le.trans_eq (by simp [budget]),?_,?_⟩
  · intro L hL x hx
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hL
    cases he : f x <;> simp [menu,he]
  · intro f hf
    exact ⟨menu f,Finset.mem_image_of_mem _ (Finset.mem_univ _),fun x _ y hy => by simp [menu,hy]⟩

private noncomputable def restriction (S : Finset StageInput) (i : ℕ) : Finset (stage i).X := by
  classical
  letI := (stage i).finiteX
  exact Finset.univ.filter (fun x => (⟨i,x⟩ : StageInput) ∈ S)

private theorem mem_restriction {S : Finset StageInput} {i : ℕ} {x : (stage i).X} :
    x ∈ restriction S i ↔ (⟨i,x⟩ : StageInput) ∈ S := by
  classical
  simp [restriction]

private theorem restriction_le (S : Finset StageInput) (i : ℕ) :
    (restriction S i).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun x => (⟨i,x⟩ : StageInput))
  · exact fun _ hx => mem_restriction.mp hx
  · intro x _ y _ h
    exact eq_of_heq (Sigma.mk.inj h).2

private theorem restriction_nonempty {S : Finset StageInput} {i : ℕ}
    (hi : i ∈ S.image Sigma.fst) : (restriction S i).Nonempty := by
  obtain ⟨⟨j,x⟩,hx,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨x,mem_restriction.mpr hx⟩

private theorem collect_covers (S : Finset StageInput) (side w : ℕ) (count : ℕ → ℕ)
    (h : ∀ i ∈ S.image Sigma.fst, LocalCover (marginalBlock side i) (restriction S i) w (count i)) :
    LocalCover (margin side) S w (1+∑ i ∈ S.image Sigma.fst, count i) := by
  classical
  let J := S.image Sigma.fst
  have hex (i : ℕ) (hi : i ∈ J) := h i hi
  choose L hCount hWidth hFit using hex
  let tabs (i : {d // d ∈ J}) := (L i i.property).image (liftStage i ∅)
  let all := insert (fun _ => ∅) (J.attach.biUnion tabs)
  refine ⟨all,?_,?_,?_⟩
  · calc
      all.card ≤ (J.attach.biUnion tabs).card+1 := Finset.card_insert_le ..
      _ ≤ (∑ j ∈ J.attach, (tabs j).card)+1 := Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ j ∈ J.attach, count j)+1 := by
        gcongr with j hj
        exact Finset.card_image_le.trans (hCount j j.property)
      _ = _ := by
        change (∑ j ∈ J.attach, count j)+1 = 1+∑ j ∈ J, count j
        rw [Finset.sum_attach,Nat.add_comm]
  · intro t ht x hx
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      by_cases he : x.1 = i.val
      · have hm : coord i x he ∈ restriction S i := mem_restriction.mpr (by rw [stage_coord i x he]; exact hx)
        simpa only [liftStage,dif_pos he] using hWidth i i.property u hu _ hm
      · simp [liftStage,he]
  · rintro f ⟨i,g,hg,rfl⟩
    by_cases hi : i ∈ J
    · obtain ⟨u,hu,hfit⟩ := hFit i hi g hg
      refine ⟨liftStage i ∅ u,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨i,hi⟩,Finset.mem_attach _ _,Finset.mem_image_of_mem _ hu⟩),?_⟩
      intro x hx y hy
      by_cases he : x.1 = i
      · have hm : coord i x he ∈ restriction S i := mem_restriction.mpr (by rw [stage_coord i x he]; exact hx)
        exact (show u (coord i x he) = liftStage i ∅ u x by simp [liftStage,he]) ▸
          hfit _ hm _ (by simpa only [liftStage,dif_pos he] using hy)
      · simp [liftStage,he] at hy
    · refine ⟨fun _ => ∅,Finset.mem_insert_self _ _,fun x hx y hy => ?_⟩
      have hn : x.1 ≠ i := fun ee => hi (ee ▸ Finset.mem_image_of_mem Sigma.fst hx)
      simp [liftStage,hn] at hy


private def atWidth (side j : ℕ) : ℕ := if j % 2 = side then 2 else 1

private theorem next_or_binding (n : ℕ) (hn : 0 < n) :
    ∃ j, cutoff j < n ∧ ∀ d, j < d → n ≤ cutoff d := by
  classical
  let eligible := (Finset.range n).filter (fun j => cutoff j < n)
  have he : eligible.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hn,by simpa only [cutoff_zero]⟩⟩
  let j := eligible.max' he
  refine ⟨j,(Finset.mem_filter.mp (eligible.max'_mem he)).2,fun d h_d => ?_⟩
  by_contra! hn'
  have hd : d ∈ eligible := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((index_le_cutoff d).trans_lt hn'),hn'⟩
  exact (not_le_of_gt h_d) (eligible.le_max' d hd)

private theorem margin_at_scale {n j : ℕ} (side : ℕ) (hn : 0 < n) (hj : cutoff j < n)
    (hlate : ∀ d, j < d → n ≤ cutoff d) : ScaledCover (margin side) 3 n (atWidth side j) := by
  classical
  intro S hS
  let count (i : ℕ) := if i < j then budget (stage i) else if i = j then 1 else 2*n
  have hwidth : 1 ≤ atWidth side j := by unfold atWidth; split <;> omega
  have hCover (i : ℕ) (hi : i ∈ S.image Sigma.fst) :
      LocalCover (marginalBlock side i) (restriction S i) (atWidth side j) (count i) := by
    by_cases hsmall : i < j
    · simpa only [count,if_pos hsmall] using (enumerate_block i side (restriction S i)).mono hwidth le_rfl
    · by_cases he : i = j
      · subst i
        by_cases hs : j % 2 = side
        · simpa only [count,if_neg hsmall,if_pos rfl,marginalBlock,atWidth,if_pos hs,
            Fintype.card_bool] using all_alphabet_cover (stage j).H (restriction S j)
        · simpa only [count,if_neg hsmall,if_pos rfl,marginalBlock,atWidth,if_neg hs] using
            constantFalse_cover (stage j).X (restriction S j)
      · have hj' : j < i := by omega
        have hS' := (restriction_le S i).trans hS
        by_cases hs : i % 2 = side
        · have hcov := (stage i).short (restriction S i) (hS'.trans (hlate i hj'))
            (restriction_nonempty hi)
          simpa only [marginalBlock,if_pos hs,count,if_neg hsmall,if_neg he] using
            hcov.mono hwidth (Nat.mul_le_mul_left _ hS')
        · simpa only [marginalBlock,if_neg hs,count,if_neg hsmall,if_neg he] using
            (constantFalse_cover (stage i).X (restriction S i)).mono hwidth (show 1 ≤ 2*n by omega)
  apply (collect_covers S side (atWidth side j) count hCover).mono le_rfl
  let J := S.image Sigma.fst
  have hJ : J.card ≤ n := Finset.card_image_le.trans hS
  have hsplit (i : ℕ) :
      count i ≤ (if i < j then budget (stage i) else 0) + (2*n+1) := by
    unfold count
    by_cases h : i < j <;> by_cases h' : i = j <;> simp [h,h']
  have hsum : ∑ i ∈ J, (if i < j then budget (stage i) else 0) ≤ cutoff j := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2)).trans (earlier_budget j)
  calc
    1 + ∑ i ∈ J, count i ≤ 1 + ∑ i ∈ J, ((if i < j then budget (stage i) else 0) + (2*n+1)) :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hsplit i)) _
    _ ≤ 1 + n + n*(2*n+1) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add (hsum.trans hj.le)
        (Nat.mul_le_mul_right _ hJ)) _
    _ ≤ (n+1)^3 := by nlinarith [Nat.zero_le (n*n*n),Nat.zero_le (n*n)]

private theorem exact_margin (side : ℕ) (hside : side < 2) :
    ExactPolynomialCover (margin side) 2 := by
  classical
  refine ⟨by decide,⟨1,0,fun S => by simpa using all_alphabet_cover (margin side) S⟩,?_⟩
  intro w hw hcover
  by_contra! hnot
  have hw' : w = 1 := by omega
  subst w
  obtain ⟨c,p,hcp⟩ := hcover
  let j := 2*(c+p)+side
  have hj : j % 2 = side := by dsimp [j]; omega
  letI := (stage j).finiteX
  let e : (stage j).X ↪ StageInput :=
    ⟨fun x => ⟨j,x⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let S := Finset.univ.map e
  obtain ⟨L,hL,hW,hFit⟩ := hcp S
  have hPart : LocalCover (stage j).H Finset.univ 1 (c*(Fintype.card (stage j).X+1)^p) := by
    let t (M : StageInput → Finset Bool) (x : (stage j).X) := M (e x)
    refine ⟨L.image t,Finset.card_image_le.trans (by simpa [S] using hL),?_,?_⟩
    · intro M hM x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hM
      exact hW u hu (e x) (Finset.mem_map_of_mem _ hx)
    · intro f hf
      have hm : liftStage j none f ∈ margin side :=
        ⟨j,f,by simpa [marginalBlock,hj] using hf,rfl⟩
      obtain ⟨M,hM,hu⟩ := hFit _ hm
      exact ⟨t M,Finset.mem_image_of_mem _ hM,fun x hx y hy => hu (e x)
        (Finset.mem_map_of_mem _ hx) y ((liftStage_same _ _ _ _).trans hy)⟩
  apply (stages j).property
  apply hPart.mono le_rfl
  let m := Fintype.card (stage j).X+1
  have hp : 0 < Fintype.card (stage j).X := by
    obtain ⟨_,_,x,_,_⟩ := (stage j).nondegenerate
    letI : Nonempty (stage j).X := ⟨x⟩
    exact Fintype.card_pos
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hbase := (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := c))).trans
    (Nat.pow_le_pow_left hm c)
  change c*m^p ≤ m^j
  exact (Nat.mul_le_mul_right _ hbase).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [j]; omega))

/-- The staggered binary case of the local-cover spectrum: both
margins and their independent product have polynomial cover width two. -/
theorem exists_staggered_binary_localCover :
    ∃ (X : Type) (F G : PartialClass X Bool), Nondegenerate F ∧ Nondegenerate G ∧
      ExactPolynomialCover F 2 ∧ ExactPolynomialCover G 2 ∧
      ExactPolynomialCover (product F G) 2 := by
  have hF := exact_margin 0 (by decide)
  have hG := exact_margin 1 (by decide)
  have hnF := nondegenerate_margin 0 (by decide)
  have hnG := nondegenerate_margin 1 (by decide)
  refine ⟨StageInput,margin 0,margin 1,hnF,hnG,hF,hG,by decide,?_,?_⟩
  · apply polynomialCover_of_scaled (p := 3)
    intro n hn
    obtain ⟨j,hj,hlate⟩ := next_or_binding n hn
    refine ⟨atWidth 0 j,atWidth 1 j,margin_at_scale 0 hn hj hlate,
      margin_at_scale 1 hn hj hlate,?_⟩
    have hj' : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj' with h | h <;> simp [atWidth,h]
  · intro w hw h
    obtain ⟨g,hg,z,v,hv⟩ := hnG
    exact hF.2.2 w hw (polynomialCover_projectLeft h hg hv)

end

end LeanPapers.DirectSums.Lists
