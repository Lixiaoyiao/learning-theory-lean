import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Field.ZMod

/-! A finite digraph of arbitrary directed girth in which every small
vertex set has a common out-neighbor.

The difference basis is obtained by the Haight–Ruzsa construction.
Only the omission of one vector is needed here. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

private noncomputable def wordRank {W : Type} {h : ℕ} (w : Fin h → W) : ℕ := by
  classical
  exact
    (Finset.univ.image w).card

private def bit {K : Type} [Zero K] [One K] (b : Bool) : K :=
  if b then 1 else 0

private def evalWord {K I : Type} [Field K] {h : ℕ} (f : (I → K) → I → K)
    (w : Fin h → I → K) (b : Fin h → Bool) (i : I) : K :=
  ∑ j, (f (w j) i + bit (b j) * w j i)

private structure LowRankOmission (K : Type) [Field K] (h l : ℕ) where
  I : Type
  finite : Fintype I
  f : (I → K) → I → K
  target : I → K
  omitted : ∀ (w : Fin h → I → K) (b : Fin h → Bool),
    (wordRank w ≤ l) → evalWord f w b ≠ target

private theorem finite_fiberCard_ne_zero {K W : Type} [Field K] [DecidableEq W]
    {h : ℕ} (hc : ∀ n : ℕ, 0 < n → n ≤ h → (n : K) ≠ 0)
    (w : Fin h → W) (x : W) (j : Fin h) (hj : w j = x) :
    ((Finset.univ.filter (fun i => w i = x)).card : K) ≠ 0 := by
  apply hc
  · exact Finset.card_pos.mpr ⟨j,by simp [hj]⟩
  · exact (Finset.card_filter_le _ _).trans_eq (by simp)

private noncomputable def LowRankOmission.step {K : Type} [Field K] [Fintype K]
    {h l : ℕ} (hc : ∀ n : ℕ, 0 < n → n ≤ h → (n : K) ≠ 0)
    (P : LowRankOmission K h l) : LowRankOmission K h (l+1) := by
  classical
  letI := P.finite
  let W := P.I → K
  let Q := (Fin h → W) × (Fin h → Bool)
  let I' := P.I ⊕ Q
  letI : DecidableEq (I' → K) := Classical.decEq _
  letI : DecidableEq W := Classical.decEq _
  let project (v : I' → K) (i : P.I) := v (.inl i)
  let fiber (w : Fin h → W) (x : W) := Finset.univ.filter (fun j => w j = x)
  let coefficient (q : Q) (x : W) : K :=
    (∑ j ∈ fiber q.1 x, bit (q.2 j)) / ((fiber q.1 x).card : K)
  let extend (v : I' → K) (i : I') : K :=
    i.elim (P.f (project v)) (fun q => -(coefficient q (project v)) * v (.inr q))
  let target : I' → K := Sum.elim P.target (fun _ => 1)
  refine ⟨I',inferInstance,extend,target,?_⟩
  intro w b hw he
  change wordRank w ≤ l+1 at hw
  let w₀ : Fin h → W := project ∘ w
  let q : Q := (w₀,b)
  have hrank : wordRank w₀ ≤ wordRank w := by
    change (Finset.univ.image (project ∘ w)).card ≤ (Finset.univ.image w).card
    rw [← Finset.image_image]
    exact Finset.card_image_le
  have h₀ : l < wordRank w₀ := by
    by_contra! hl
    apply P.omitted w₀ b hl
    funext i
    exact congrFun he (.inl i)
  have hcard : (Finset.univ.image (project ∘ w)).card = (Finset.univ.image w).card := by
    change wordRank w₀ = wordRank w
    omega
  rw [← Finset.image_image] at hcard
  have hi (a c : Fin h) (hac : w₀ a = w₀ c) : w a = w c :=
    Finset.card_image_iff.mp hcard (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ c)) hac
  let g (j : Fin h) : K :=
    -(coefficient q (w₀ j)) * w j (.inr q) + bit (b j) * w j (.inr q)
  have hsplit : ∑ j, g j = ∑ x : W, ∑ j ∈ fiber w₀ x, g j := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g]
  have hzero (x : W) : ∑ j ∈ fiber w₀ x, g j = 0 := by
    by_cases hx : (fiber w₀ x).Nonempty
    · obtain ⟨j₀,hj₀⟩ := hx
      have hx₀ : w₀ j₀ = x := (Finset.mem_filter.mp hj₀).2
      let z := w j₀ (.inr q)
      have heq (j : Fin h) (hj : j ∈ fiber w₀ x) :
          g j = -(coefficient q x) * z + bit (b j) * z := by
        have hlocal : w₀ j = x := (Finset.mem_filter.mp hj).2
        dsimp [g,z]
        rw [hi j j₀ (hlocal.trans hx₀.symm),hlocal]
      rw [Finset.sum_congr rfl heq,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,← Finset.sum_mul]
      have hne : ((fiber w₀ x).card : K) ≠ 0 := finite_fiberCard_ne_zero hc w₀ x j₀ hx₀
      change ((fiber w₀ x).card : K) * (-((∑ j ∈ fiber w₀ x, bit (b j)) /
        ((fiber w₀ x).card : K)) * z) + (∑ j ∈ fiber w₀ x, bit (b j)) * z = 0
      rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ hne,neg_mul,neg_add_cancel]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hx]
  have hsum : ∑ j, g j = 0 := by simp [hsplit,hzero]
  have ht : ∑ j, g j = 1 := congrFun he (.inr q)
  exact zero_ne_one (hsum.symm.trans ht)

private noncomputable def lowRankOmission {K : Type} [Field K] [Fintype K] {h : ℕ}
    (hh : 0 < h) (hc : ∀ n : ℕ, 0 < n → n ≤ h → (n : K) ≠ 0) :
    ∀ l : ℕ, LowRankOmission K h l
  | 0 => ⟨Empty,inferInstance,id,0,by
      classical
      intro w _ hw
      letI : DecidableEq (Empty → K) := Classical.decEq _
      have hpos : 0 < wordRank w := by
        unfold wordRank
        exact
          Finset.card_pos.mpr ⟨w ⟨0,hh⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact False.elim ((Nat.not_lt_zero _) (hpos.trans_le hw))⟩
  | l+1 => (lowRankOmission hh hc l).step hc

private theorem exists_differenceBasis_avoiding_sum (h : ℕ) (hh : 0 < h) :
    ∃ (I : Type) (_ : Fintype I) (p : ℕ) (_ : Fact (Nat.Prime p)) (A : Set (I → ZMod p)),
      (∀ z, ∃ a ∈ A, ∃ b ∈ A, a-b=z) ∧
      (∀ w : Fin h → I → ZMod p, (∀ j, w j ∈ A) → ∑ j, w j ≠ 0) := by
  classical
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (h+1)
  letI : Fact (Nat.Prime p) := ⟨hprime⟩
  let K := ZMod p
  have hc (n : ℕ) (hn : 0 < n) (hnh : n ≤ h) : (n : K) ≠ 0 :=
    fun hn0 => (show ¬p ≤ n by omega) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hn0))
  let P := lowRankOmission (K := K) hh hc h
  let shift (i : P.I) : K := P.target i / (h : K)
  let basis (v : P.I → K) (s : Bool) : P.I → K :=
    fun i => P.f v i + bit s * v i - shift i
  let A : Set (P.I → K) := {z | ∃ v s, basis v s = z}
  refine ⟨P.I,P.finite,p,inferInstance,A,?_,?_⟩
  · intro v
    refine ⟨basis v true,⟨v,true,rfl⟩,basis v false,⟨v,false,rfl⟩,?_⟩
    funext i
    change basis v true i - basis v false i = v i
    simp [basis,bit]
  · intro w hw hsum
    choose v s hv using hw
    letI : DecidableEq (P.I → K) := Classical.decEq _
    have hcard : wordRank v ≤ h := by unfold wordRank; exact Finset.card_image_le.trans_eq (by simp)
    apply P.omitted v s hcard
    funext i
    have hsum' : ∑ j, w j i = 0 := by simpa [Finset.sum_apply] using congrFun hsum i
    have heq : ∑ j, w j i = ∑ j, basis (v j) (s j) i :=
      Finset.sum_congr rfl (fun j _ => (congrFun (hv j) i).symm)
    rw [heq] at hsum'
    simp only [basis,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_eq_zero] at hsum'
    unfold evalWord shift at *
    rw [hsum']
    exact mul_div_cancel₀ _ (hc h hh le_rfl)


/-- A directed walk with a prescribed length, allowing repeated vertices. -/
inductive SeedWalk {W : Type} (arc : W → W → Prop) : ℕ → W → W → Prop where
  | nil (x) : SeedWalk arc 0 x x
  | cons {n x y z} : arc x y → SeedWalk arc n y z → SeedWalk arc (n+1) x z

namespace SeedWalk

theorem append {W : Type} {arc : W → W → Prop} {m n : ℕ} {x y z : W}
    (p : SeedWalk arc m x y) (q : SeedWalk arc n y z) : SeedWalk arc (m+n) x z := by
  induction p with
  | nil => simpa using q
  | @cons m x u y h p ih =>
    simpa only [Nat.succ_add] using SeedWalk.cons h (ih q)

private theorem differences {W : Type} [AddCommGroup W] {D : Set W}
    {n : ℕ} {x y : W} (p : SeedWalk (fun x y => y-x ∈ D) n x y) :
    ∃ l : List W, l.length = n ∧ (∀ t ∈ l, t ∈ D) ∧ l.sum = y-x := by
  induction p with
  | nil => simp
  | @cons m x u y h _ ih =>
    obtain ⟨l,hlen,hmem,hsum⟩ := ih
    refine ⟨(u-x)::l,by simp [hlen],?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h'
      · exact h
      · exact hmem _ h'
    · simp only [List.sum_cons,hsum]
      abel

private theorem repeated_avoids {W : Type} [AddCommGroup W] {D : Set W}
    {h n : ℕ} {x : W} (hdvd : n ∣ h)
    (havoid : ∀ w : Fin h → W, (∀ j, w j ∈ D) → ∑ j, w j ≠ 0) :
    ¬SeedWalk (fun x y => y-x ∈ D) n x x := by
  intro p
  obtain ⟨l,hlen,hmem,hsum⟩ := differences p
  obtain ⟨q,hq⟩ := hdvd
  let L := (List.replicate q l).flatten
  have hL : L.length = h := by simp [L,List.length_flatten,hlen,hq,Nat.mul_comm]
  let word (j : Fin h) := L.get (Fin.cast hL.symm j)
  have hm (j : Fin h) : word j ∈ D := by
    have hw : word j ∈ L := List.get_mem L _
    obtain ⟨M,hM,hwM⟩ := List.mem_flatten.mp hw
    rw [(List.mem_replicate.mp hM).2] at hwM
    exact hmem _ hwM
  have rebuild (m : ℕ) (hm : L.length = m) :
      List.ofFn (fun i : Fin m => L.get (i.cast hm.symm)) = L := by
    subst m
    exact List.ofFn_get L
  have hWord : List.ofFn word = L := rebuild h hL
  have hS : L.sum = 0 := by
    simp [L,List.sum_flatten,hsum]
  exact havoid word hm (by rw [← List.sum_ofFn,hWord,hS])

private def walkPower {W : Type} (arc : W → W → Prop) (d : ℕ) (x y : W) : Prop :=
  ∃ n, 0 < n ∧ n ≤ d ∧ SeedWalk arc n x y

private theorem walkPower_lift {W : Type} {arc : W → W → Prop} {d n : ℕ} {x y : W}
    (p : SeedWalk (walkPower arc d) n x y) :
    ∃ k, n ≤ k ∧ k ≤ n*d ∧ SeedWalk arc k x y := by
  induction p with
  | nil => exact ⟨0,by simp,by simp,.nil _⟩
  | @cons n x y z h p ih =>
    obtain ⟨i,hi,hid,pa⟩ := h
    obtain ⟨j,hnj,hjd,pb⟩ := ih
    refine ⟨i+j,by omega,?_,pa.append pb⟩
    rw [Nat.succ_mul]
    omega

private theorem common_walkPower_neighbor {W : Type} [Nonempty W] {arc : W → W → Prop}
    (h : ∀ x y, ∃ z, arc x z ∧ arc y z) (S : Finset W) :
    ∃ z, ∀ x ∈ S, walkPower arc S.card x z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary W,by simp⟩
  | @insert t S ht ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,htv,huv⟩ := h t u
    refine ⟨v,?_⟩
    intro x hx
    rw [Finset.card_insert_of_notMem ht]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨1,by simp,by omega,.cons htv (.nil _)⟩
    · obtain ⟨k,hk,hkS,pp⟩ := hu x hx'
      exact ⟨k+1,by omega,by omega,pp.append (.cons huv (.nil _))⟩

end SeedWalk

/-- Every finite threshold of directed girth can coexist with a common
out-neighbor for each set of at most `d` vertices. -/
theorem exists_finite_largeGirth_commonOutNeighbor (T d : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (arc : W → W → Prop),
      (∀ x, ¬arc x x) ∧
      (∀ n, 0 < n → n ≤ T → ∀ x, ¬SeedWalk arc n x x) ∧
      (∀ S : Finset W, S.card ≤ d → ∃ y, ∀ x ∈ S, arc x y) := by
  classical
  let L := max T 1 * max d 1
  let h := L.factorial
  have hh : 0 < h := Nat.factorial_pos _
  obtain ⟨I,hI,p,hp,D,hD,havoid⟩ := exists_differenceBasis_avoiding_sum h hh
  letI := hI
  letI := hp
  let W := I → ZMod p
  let base (x y : W) := y-x ∈ D
  let arc := SeedWalk.walkPower base (max d 1)
  have hbase (x y : W) : ∃ z, base x z ∧ base y z := by
    obtain ⟨a,ha,b,hb,hab⟩ := hD (y-x)
    let z := x+a
    have hz : z-y = b := by
      calc
        z-y = a-(y-x) := by dsimp [z]; abel
        _ = b := by rw [← hab]; abel
    exact ⟨z,by simpa [base,z],by simpa [base,hz]⟩
  have hno (n : ℕ) (hn : 0 < n) (hnT : n ≤ max T 1) (x : W) :
      ¬SeedWalk arc n x x := by
    intro loop
    obtain ⟨k,hkn,hkT,lp⟩ := SeedWalk.walkPower_lift loop
    have hkL : k ≤ L := hkT.trans (Nat.mul_le_mul_right _ hnT)
    exact SeedWalk.repeated_avoids (Nat.dvd_factorial (hn.trans_le hkn) hkL) havoid lp
  refine ⟨W,inferInstance,⟨0⟩,arc,
    fun x hx => hno 1 (by simp) (le_max_right _ _) x (.cons hx (.nil _)),
    fun n hn hnT x => hno n hn (hnT.trans (le_max_left _ _)) x,?_⟩
  intro S hS
  obtain ⟨z,hz⟩ := SeedWalk.common_walkPower_neighbor hbase S
  refine ⟨z,fun x hx => ?_⟩
  obtain ⟨k,hk,hkS,w⟩ := hz x hx
  exact ⟨k,hk,hkS.trans (hS.trans (le_max_left _ _)),w⟩

end LeanPapers.DirectSums
