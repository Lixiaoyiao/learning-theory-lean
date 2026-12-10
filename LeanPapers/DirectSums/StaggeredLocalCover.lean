import LeanPapers.DirectSums.RandomDelayedBinary
import LeanPapers.DirectSums.DelayedPowerCover

/-! Staggered and synchronized realizations of finite local-cover widths. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators

namespace Staggered

noncomputable section

structure CoverBlock (alphabet : Bool → ℕ) (r : ℕ) (width : Bool → ℕ) (p : ℕ) where
  threshold : ℕ
  X : Type
  finiteX : Fintype X
  H : (side : Bool) → PartialClass X (Fin (alphabet side))
  nondegenerate : ∀ side, Nondegenerate (H side)
  full : ∀ (side) (S : Finset X), LocalCover (H side) S (width side) 1
  short : ∀ (side) (S : Finset X), S.card ≤ threshold → S.Nonempty →
    LocalCover (H side) S 1 ((2*S.card)^(r+1))
  hard : ∀ side, ¬LocalCover (H side) (@Finset.univ X finiteX) (width side-1)
    ((@Fintype.card X finiteX+1)^p)

private theorem exists_stage {A w : Bool → ℕ} (r n p : ℕ)
    (hpos : ∀ side, 0 < w side) (hA : ∀ side, w side ≤ A side)
    (hpow : ∀ side, w side ≤ 2^(r+1)) :
    Nonempty {B : CoverBlock A r w p // B.threshold = n} := by
  obtain ⟨X,hX,F,hF,hShort,hHard⟩ := DelayedBinary.exists_delayed_binary n ((r+1)*p+r)
  letI := hX
  have hr (side : Bool) := delayed_power_relabel (k := w side) (a := A side)
    (r := r) (p := p) hF hShort hHard (hpos side) (hA side) (hpow side)
  choose G hG hFull hS hErr using hr
  exact ⟨⟨⟨n,PowerSpace X r,inferInstance,G,hG,hFull,hS,hErr⟩,rfl⟩⟩

noncomputable def budget {A w : Bool → ℕ} {r p : ℕ} (B : CoverBlock A r w p) : ℕ := by
  classical
  letI := B.finiteX
  exact max (Fintype.card (B.X → Option (Fin (A false)))) (Fintype.card (B.X → Option (Fin (A true))))

structure Sequence (A : Bool → ℕ) (r : ℕ) (w : ℕ → Bool → ℕ) where
  stage : ∀ d, CoverBlock A r (w d) d
  cutoff_zero : (stage 0).threshold = 0
  cutoff_succ : ∀ d, (stage (d+1)).threshold = (stage d).threshold + budget (stage d) + 1

def makeSequence {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
    (hpos : ∀ d side, 0 < w d side) (hA : ∀ d side, w d side ≤ A side)
    (hpow : ∀ d side, w d side ≤ 2^(r+1)) : Sequence A r w := by
  let stageFor (d : ℕ) (T : ℕ) :=
    Classical.choice (exists_stage r T d (hpos d) (hA d) (hpow d))
  let stageAt : (d : ℕ) → CoverBlock A r (w d) d :=
    Nat.rec (motive := fun d => CoverBlock A r (w d) d) (stageFor 0 0).val
      (fun d prev => (stageFor (d+1) (prev.threshold + budget prev + 1)).val)
  refine ⟨stageAt,(stageFor 0 0).property,fun d => ?_⟩
  exact (stageFor (d+1) ((stageAt d).threshold + budget (stageAt d) + 1)).property

variable {A : Bool → ℕ} {r : ℕ} {w : ℕ → Bool → ℕ}
variable (B : Sequence A r w)

private abbrev cutoff (d : ℕ) := (B.stage d).threshold
abbrev StageInput := Σ d : ℕ, (B.stage d).X

private theorem index_le_cutoff (d : ℕ) : d ≤ cutoff B d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    change d ≤ (B.stage d).threshold at ih
    change d+1 ≤ (B.stage (d+1)).threshold
    rw [B.cutoff_succ]
    omega

private theorem earlier_budget (d : ℕ) : ∑ j ∈ Finset.range d, budget (B.stage j) ≤ cutoff B d := by
  induction d with
  | zero => simp [B.cutoff_zero]
  | succ d ih =>
    change _ ≤ (B.stage d).threshold at ih
    change _ ≤ (B.stage (d+1)).threshold
    rw [Finset.sum_range_succ,B.cutoff_succ]
    omega

private def coord (i : ℕ) (x : StageInput B) (h : x.1 = i) : (B.stage i).X :=
  cast (congrArg (fun d => (B.stage d).X) h) x.2

private def liftStage {R : Type} (i : ℕ) (default : R) (f : (B.stage i).X → R)
    (x : StageInput B) : R :=
  if h : x.1 = i then f (coord B i x h) else default

private theorem liftStage_same {R : Type} (i : ℕ) (d : R) (f : (B.stage i).X → R) (x : (B.stage i).X) :
    liftStage B i d f ⟨i,x⟩ = f x := by unfold liftStage coord; rw [dif_pos rfl]; rfl

private theorem stage_coord (i : ℕ) (x : StageInput B) (h : x.1 = i) :
    (⟨i,coord B i x h⟩ : StageInput B) = x := by
  obtain ⟨j,y⟩ := x
  change j = i at h
  subst j
  rfl


def margin (side : Bool) : PartialClass (StageInput B) (Fin (A side)) :=
  {f | ∃ i, ∃ g ∈ (B.stage i).H side, f = liftStage B i none g}

theorem nondegenerate_margin (side : Bool) : Nondegenerate (margin B side) := by
  obtain ⟨f,hf,x,y,hy⟩ := (B.stage 0).nondegenerate side
  exact ⟨_,⟨0,f,hf,rfl⟩,⟨0,x⟩,y,(liftStage_same B _ _ _ _).trans hy⟩

private theorem enumerate_block (i : ℕ) (side : Bool) (S : Finset (B.stage i).X) :
    LocalCover ((B.stage i).H side) S 1 (budget (B.stage i)) := by
  classical
  letI := (B.stage i).finiteX
  let menu (f : (B.stage i).X → Option (Fin (A side))) (x : (B.stage i).X) : Finset (Fin (A side)) :=
    (f x).elim ∅ (fun y => {y})
  refine ⟨Finset.univ.image menu,Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ]
    unfold budget
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro L hL x hx
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hL
    cases he : f x <;> simp [menu,he]
  · intro f hf
    exact ⟨menu f,Finset.mem_image_of_mem _ (Finset.mem_univ _),fun x _ y hy => by simp [menu,hy]⟩

private noncomputable def restriction (S : Finset (StageInput B)) (i : ℕ) : Finset (B.stage i).X := by
  classical
  letI := (B.stage i).finiteX
  exact Finset.univ.filter (fun x => (⟨i,x⟩ : StageInput B) ∈ S)

private theorem mem_restriction {S : Finset (StageInput B)} {i : ℕ} {x : (B.stage i).X} :
    x ∈ restriction B S i ↔ (⟨i,x⟩ : StageInput B) ∈ S := by
  classical
  simp [restriction]

private theorem restriction_le (S : Finset (StageInput B)) (i : ℕ) :
    (restriction B S i).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun x => (⟨i,x⟩ : StageInput B))
  · exact fun _ hx => (mem_restriction B).mp hx
  · intro x _ y _ h
    exact eq_of_heq (Sigma.mk.inj h).2

private theorem restriction_nonempty {S : Finset (StageInput B)} {i : ℕ}
    (hi : i ∈ S.image Sigma.fst) : (restriction B S i).Nonempty := by
  obtain ⟨⟨j,x⟩,hx,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨x,(mem_restriction B).mpr hx⟩

private theorem collect_covers (S : Finset (StageInput B)) (side : Bool) (width : ℕ) (count : ℕ → ℕ)
    (h : ∀ i ∈ S.image Sigma.fst, LocalCover ((B.stage i).H side) (restriction B S i) width (count i)) :
    LocalCover (margin B side) S width (1+∑ i ∈ S.image Sigma.fst, count i) := by
  classical
  let J := S.image Sigma.fst
  have hex (i : ℕ) (hi : i ∈ J) := h i hi
  choose L hCount hWidth hFit using hex
  let tabs (i : {d // d ∈ J}) := (L i i.property).image (liftStage B i ∅)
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
      · have hm : coord B i x he ∈ restriction B S i := (mem_restriction B).mpr (by rw [stage_coord B i x he]; exact hx)
        simpa only [liftStage,dif_pos he] using hWidth i i.property u hu _ hm
      · simp [liftStage,he]
  · rintro f ⟨i,g,hg,rfl⟩
    by_cases hi : i ∈ J
    · obtain ⟨u,hu,hfit⟩ := hFit i hi g hg
      refine ⟨liftStage B i ∅ u,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨i,hi⟩,Finset.mem_attach _ _,Finset.mem_image_of_mem _ hu⟩),?_⟩
      intro x hx y hy
      by_cases he : x.1 = i
      · have hm : coord B i x he ∈ restriction B S i := (mem_restriction B).mpr (by rw [stage_coord B i x he]; exact hx)
        exact (show u (coord B i x he) = liftStage B i ∅ u x by simp [liftStage,he]) ▸
          hfit _ hm _ (by simpa only [liftStage,dif_pos he] using hy)
      · simp [liftStage,he] at hy
    · refine ⟨fun _ => ∅,Finset.mem_insert_self _ _,fun x hx y hy => ?_⟩
      have hn : x.1 ≠ i := fun ee => hi (ee ▸ Finset.mem_image_of_mem Sigma.fst hx)
      simp [liftStage,hn] at hy



private theorem cutoff_strict : StrictMono (cutoff B) := strictMono_nat_of_lt_succ
  (fun d => by change (B.stage d).threshold < (B.stage (d+1)).threshold
               rw [B.cutoff_succ]; omega)

private theorem critical_stage (n : ℕ) (hn : 0 < n) :
    ∃ j, cutoff B j < n ∧ ∀ d, j < d → n ≤ cutoff B d := by
  classical
  let eligible := (Finset.range n).filter (fun j => cutoff B j < n)
  have he : eligible.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hn,by simpa only [cutoff,B.cutoff_zero]⟩⟩
  let j := eligible.max' he
  refine ⟨j,(Finset.mem_filter.mp (eligible.max'_mem he)).2,fun d h_d => ?_⟩
  by_contra! hn'
  have hd : d ∈ eligible := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((index_le_cutoff B d).trans_lt hn'),hn'⟩
  exact (not_le_of_gt h_d) (eligible.le_max' d hd)

private theorem margin_at_scale {n j : ℕ} (side : Bool) (hn : 0 < n) (hj : cutoff B j < n)
    (hlate : ∀ d, j < d → n ≤ cutoff B d) (hwidth : 1 ≤ w j side) :
    ScaledCover (margin B side) (2*(r+1)+2) n (w j side) := by
  classical
  intro S hS
  let Q := (2*n)^(r+1)
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  let count (i : ℕ) := if i < j then budget (B.stage i) else if i = j then 1 else Q
  have hCover (i : ℕ) (hi : i ∈ S.image Sigma.fst) :
      LocalCover ((B.stage i).H side) (restriction B S i) (w j side) (count i) := by
    by_cases hsmall : i < j
    · simpa only [count,if_pos hsmall] using (enumerate_block B i side (restriction B S i)).mono hwidth le_rfl
    · by_cases he : i = j
      · subst i
        simpa only [count,if_neg hsmall,if_pos rfl] using (B.stage j).full side (restriction B S j)
      · have hj' : j < i := by omega
        have hS' := (restriction_le B S i).trans hS
        have hcov := (B.stage i).short side (restriction B S i) (hS'.trans (hlate i hj'))
          (restriction_nonempty B hi)
        simpa only [count,if_neg hsmall,if_neg he] using hcov.mono hwidth
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hS') _)
  apply (collect_covers B S side (w j side) count hCover).mono le_rfl
  let J := S.image Sigma.fst
  have hJ : J.card ≤ n := Finset.card_image_le.trans hS
  have hsplit (i : ℕ) : count i ≤ (if i < j then budget (B.stage i) else 0) + Q := by
    by_cases h : i < j <;> by_cases h' : i = j <;> simp [count,h,h',hQ]
  have hsum : ∑ i ∈ J, (if i < j then budget (B.stage i) else 0) ≤ cutoff B j := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2)).trans (earlier_budget B j)
  have hQ' : Q ≤ (n+1)^(2*(r+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith : 2*n ≤ (n+1)^2) _
  calc
    1 + ∑ i ∈ J, count i ≤ 1 + ∑ i ∈ J, ((if i < j then budget (B.stage i) else 0) + Q) :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hsplit i)) _
    _ ≤ 1+n+n*Q := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add (hsum.trans hj.le) (Nat.mul_le_mul_right _ hJ)) _
    _ ≤ (n+1)^2*Q := by
      calc
        _ ≤ (n+1)*Q+n*Q := Nat.add_le_add_right
          (by simpa only [mul_one,Nat.add_comm] using Nat.mul_le_mul_left (n+1) hQ) _
        _ = (2*n+1)*Q := by rw [← add_mul]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ (n+1)^2*(n+1)^(2*(r+1)) := Nat.mul_le_mul_left _ hQ'
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem product_upper (hp : ∀ d side, 0 < w d side) {c : ℕ}
    (hW : ∀ d, w d false * w d true ≤ c) :
    PolynomialCover (product (margin B false) (margin B true)) c := by
  apply polynomialCover_of_scaled (p := 2*(r+1)+2)
  intro n hn
  obtain ⟨j,hj,hlate⟩ := critical_stage B n hn
  exact ⟨_,_,margin_at_scale B false hn hj hlate (hp j false),
    margin_at_scale B true hn hj hlate (hp j true),hW j⟩

private theorem pullback_cover {X Y Z : Type} {F : PartialClass X Y} {G : PartialClass Z Y}
    (e : X ↪ Z) (hConcept : ∀ f ∈ F, ∃ g ∈ G, ∀ x, g (e x) = f x)
    {S : Finset X} {u c : ℕ} (h : LocalCover G (S.map e) u c) :
    LocalCover F S u c := by
  classical
  obtain ⟨tables,hc,hw,hfit⟩ := h
  let tab (t : Z → Finset Y) (x : X) := t (e x)
  refine ⟨tables.image tab,Finset.card_image_le.trans hc,?_,?_⟩
  · intro t ht x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact hw _ hu _ (Finset.mem_map_of_mem _ hx)
  · intro f hf
    obtain ⟨g,hg,hfg⟩ := hConcept f hf
    obtain ⟨t,ht,htFit⟩ := hfit g hg
    exact ⟨tab t,Finset.mem_image_of_mem _ ht,fun x hx y hy =>
      htFit (e x) (Finset.mem_map_of_mem _ hx) y ((hfg x).trans hy)⟩

private def incl (i : ℕ) : (B.stage i).X ↪ StageInput B :=
  ⟨fun x => ⟨i,x⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

private theorem incl_lift (i : ℕ) (side : Bool) :
    ∀ f ∈ (B.stage i).H side, ∃ g ∈ margin B side, ∀ x, g (incl B i x) = f x :=
  fun f hf => ⟨liftStage B i none f,⟨i,f,hf,rfl⟩,fun x => liftStage_same B _ _ _ x⟩

theorem margin_lower (side : Bool) {k : ℕ} (hBig : ∀ n, ∃ j ≥ n, k ≤ w j side) :
    ∀ u < k, ¬PolynomialCover (margin B side) u := by
  classical
  intro u hu hCover
  obtain ⟨c,p,hcp⟩ := hCover
  obtain ⟨j,hj,hj_width⟩ := hBig (c+p)
  letI := (B.stage j).finiteX
  let M := Fintype.card (B.stage j).X+1
  have hp : 0 < Fintype.card (B.stage j).X := by
    obtain ⟨_,_,x,_,_⟩ := (B.stage j).nondegenerate side
    letI : Nonempty (B.stage j).X := ⟨x⟩
    exact Fintype.card_pos
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hcount : c*M^p ≤ M^j := by
    have hc := (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := c))).trans
      (Nat.pow_le_pow_left hM c)
    exact (Nat.mul_le_mul_right _ hc).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) hj)
  have h := pullback_cover (incl B j) (incl_lift B j side) (hcp (Finset.univ.map (incl B j)))
  apply (B.stage j).hard side
  apply h.mono (by omega)
  simpa [M] using hcount

theorem product_lower {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hBoth : ∀ n, ∃ j ≥ n, k ≤ w j false ∧ l ≤ w j true) :
    ∀ u < k*l, ¬PolynomialCover (product (margin B false) (margin B true)) u := by
  classical
  intro u hu hCover
  obtain ⟨c,p,hcp⟩ := hCover
  obtain ⟨j,hj,hjk,hjl⟩ := hBoth (c+2*p+1)
  letI := (B.stage j).finiteX
  let e := incl B j
  let S : Finset ((B.stage j).X × (B.stage j).X) := Finset.univ ×ˢ Finset.univ
  let M := Fintype.card (B.stage j).X+1
  have hp : 0 < Fintype.card (B.stage j).X := by
    obtain ⟨_,_,x,_,_⟩ := (B.stage j).nondegenerate false
    letI : Nonempty (B.stage j).X := ⟨x⟩
    exact Fintype.card_pos
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hcount : c*(S.card+1)^p * Fintype.card (B.stage j).X ≤ M^j := by
    have hc := (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := c))).trans
      (Nat.pow_le_pow_left hM c)
    have hS : S.card+1 ≤ M^2 := by
      simp only [S,Finset.card_product,Finset.card_univ,M]
      nlinarith
    calc
      _ ≤ M^c*(M^2)^p*M := Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hS p))
        (Nat.le_succ _)
      _ ≤ _ := by rw [← pow_mul,← pow_add,← pow_succ]; exact Nat.pow_le_pow_right (by omega) hj
  have he : ∀ f ∈ product ((B.stage j).H false) ((B.stage j).H true),
      ∃ g ∈ product (margin B false) (margin B true), ∀ x, g ((e.prodMap e) x) = f x := by
    rintro _ ⟨f,hf,g,hg,rfl⟩
    obtain ⟨f',hf',hF'⟩ := incl_lift B j false f hf
    obtain ⟨g',hg',hG'⟩ := incl_lift B j true g hg
    refine ⟨_,⟨f',hf',g',hg',rfl⟩,fun x => ?_⟩
    change pairLabels (f' (e x.1)) (g' (e x.2)) = pairLabels (f x.1) (g x.2)
    rw [hF',hG']
  have hC := pullback_cover (e.prodMap e) he (hcp (S.map (e.prodMap e)))
  rw [Finset.card_map] at hC
  rcases finite_grid hu hC with h | h
  · exact (B.stage j).hard false (h.mono (by omega)
      ((Nat.le_mul_of_pos_right _ hp).trans hcount))
  · exact (B.stage j).hard true (h.mono (by omega) (by simpa using hcount))

def widthSchedule (a b u v : ℕ) (d : ℕ) (side : Bool) : ℕ :=
  if d%3 = 0 then (if side then 1 else a)
  else if d%3 = 1 then (if side then b else 1)
  else if side then v else u

/-- Every admissible product width in the local-cover spectrum is
realized by finite-alphabet partial classes. -/
theorem exists_localCover_product_width {a b u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hua : u ≤ a) (hvb : v ≤ b) (hmax : max a b ≤ u*v) :
    ∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Nondegenerate F ∧ Nondegenerate G ∧ ExactPolynomialCover F a ∧
        ExactPolynomialCover G b ∧ ExactPolynomialCover (product F G) (u*v) := by
  classical
  let r := max a b
  let A (side : Bool) := if side then b else a
  let w := widthSchedule a b u v
  have hA (d : ℕ) (side : Bool) : w d side ≤ A side := by
    cases side <;> simp only [w,widthSchedule,A,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hPos (d : ℕ) (side : Bool) : 0 < w d side := by
    cases side <;> simp only [w,widthSchedule,Bool.false_eq_true,if_false,if_true] <;> split <;>
      (try split) <;> omega
  have hpow (d : ℕ) (side : Bool) : w d side ≤ 2^(r+1) := by
    have he : A side ≤ r := by cases side <;> simp [A,r]
    exact ((hA d side).trans he).trans
      (Nat.le_of_lt ((Nat.lt_succ_self r).trans (Nat.lt_pow_self (by decide : 1 < 2))))
  let B := makeSequence (r := r) hPos hA hpow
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
  have hPoly (side : Bool) : PolynomialCover (margin B side) (A side) := by
    have h := compressible_full_alphabet (margin B side)
    simpa using h.polynomialCover
  refine ⟨StageInput B,F,G,nondegenerate_margin B false,nondegenerate_margin B true,
    ⟨hu.trans_le hua,hPoly false,?_⟩,⟨hv.trans_le hvb,hPoly true,?_⟩,
    ⟨Nat.mul_pos hu hv,product_upper B hPos hCap,?_⟩⟩
  · intro k _ hc
    by_contra! hh
    exact margin_lower B false hbF k hh hc
  · intro k _ hc
    by_contra! hh
    exact margin_lower B true hbG k hh hc
  · intro k _ hc
    by_contra! hh
    exact product_lower B hu hv hSync k hh hc

/-- The full polynomial local-cover spectrum. Every attainable integer
is already realized with the two prescribed finite label alphabets. -/
theorem localCover_spectrum_iff {a b c : ℕ} :
    (∃ (X : Type) (F : PartialClass X (Fin a)) (G : PartialClass X (Fin b)),
      Nondegenerate F ∧ Nondegenerate G ∧ ExactPolynomialCover F a ∧
        ExactPolynomialCover G b ∧ ExactPolynomialCover (product F G) c) ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ a ∧ v ≤ b ∧ max a b ≤ c ∧ c = u*v := by
  constructor
  · rintro ⟨_,F,G,hFn,hGn,hF,hG,hP⟩
    exact local_spectrum_necessary hFn hGn hF hG hP
  · rintro ⟨u,v,hu,hv,hua,hvb,hmax,rfl⟩
    exact exists_localCover_product_width hu hv hua hvb hmax

/-- A margin attaining the whole alphabet as its polynomial-cover
threshold also attains that alphabet as its compression threshold. -/
theorem exactCompression_of_full_alphabet_localCover {X Y : Type} [Fintype Y]
    {F : PartialClass X Y} (h : ExactPolynomialCover F (Fintype.card Y)) :
    ExactCompression F (Fintype.card Y) :=
  ⟨h.1,compressible_full_alphabet F,fun k hk hC => h.2.2 k hk hC.polynomialCover⟩

end

end Staggered
end LeanPapers.DirectSums.Lists
