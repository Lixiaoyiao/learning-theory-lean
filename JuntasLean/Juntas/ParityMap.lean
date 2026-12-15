import Juntas.MajorityBasis
import Juntas.Channel

/-! Noisy sparse parity to disjoint majorities. Matrices are stored by
columns. An input row has one public response plus the selected columns. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

abbrev BinaryInput (ι J : Type) := (J → Cube ι) × Cube ι

def columns (S : Finset J) (A : J → Cube ι) : Cube ι :=
  fun i => parity (fun j => decide (j ∈ S)) (fun j => A j i)

omit [Fintype ι] [DecidableEq ι] in
theorem columns_sign (S : Finset J) (A : J → Cube ι) (i : ι) :
    signBit (columns S A i) = ∏ j ∈ S, signBit (A j i) := by
  rw [columns,parity_sign]
  unfold chi
  simp only [decide_eq_true_eq]
  rw [← prod_filter]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem columns_empty (A : J → Cube ι) : columns ∅ A = zeros _ := by
  funext i
  apply signBit_injective
  rw [columns_sign]
  simp [zeros,signBit]

omit [Fintype ι] [DecidableEq ι] in
theorem columns_insert (A : J → Cube ι) {S : Finset J} {j : J} (hj : j ∉ S) :
    columns (insert j S) A = shift (A j) (columns S A) := by
  funext i
  apply signBit_injective
  rw [columns_sign,shift,signBit_xor,columns_sign,prod_insert hj]

omit [Fintype ι] [DecidableEq ι] in
theorem columns_natural {L : Cube ι → Cube ι} (hL : BinaryLinear L)
    (S : Finset J) (A : J → Cube ι) :
    columns S (L ∘ A) = L (columns S A) := by
  induction S using Finset.induction_on with
  | empty => rw [columns_empty,columns_empty,hL.zero]
  | insert _ _ h ih =>
    rw [columns_insert _ h,columns_insert _ h,ih,hL]
    rfl

def majorityTarget (S : Finset J) (p : BinaryInput ι J) : Bool :=
  maj (shift p.2 (columns S p.1))

def binaryChange (L : Equiv.Perm (Cube ι)) (c : Cube ι) (J : Type) :
    Equiv.Perm (BinaryInput ι J) :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => L)
    (L.trans (Function.Involutive.toPerm _ (shift_involutive c)))

omit [Fintype ι] [DecidableEq ι] in
theorem transformed_equation (S : Finset J) (L : Equiv.Perm (Cube ι)) (hl : BinaryLinear L)
    (A : J → Cube ι) (c e : Cube ι) :
    binaryChange L c J (A,shift (columns S A) e) =
      (L ∘ A,shift (columns S (L ∘ A)) (shift c (L e))) := by
  change (L ∘ A, shift (L (shift (columns S A) e)) c) = _
  rw [columns_natural hl,hl,shift_assoc,shift_comm (L e)]

omit [DecidableEq ι] in
theorem target_id (S : Finset J) (A : J → Cube ι) (y : Cube ι) :
    majorityTarget S (A,shift (columns S A) y) = maj y := by
  change maj (shift (shift (columns S A) y) (columns S A)) = _
  rw [shift_comm (columns S A),shift_assoc,shift_cancel,shift_zeros]

theorem balanced_majority_prior (ho : oddSize ι) (μ : Law (Cube ι))
    (hd : (Fintype.card (Cube ι) : ℝ) * (1-μ.w (zeros ι)) < 1/2)
    (hs : ∀ e, 0 < μ.w e → wt e ≤ Fintype.card ι / 64) :
    ∃ (L : Cube ι → Equiv.Perm (Cube ι)) (π : Law (Cube ι)),
      (∀ c, BinaryLinear (L c)) ∧
      (∀ c, 0 < π.w c) ∧
      (∀ c e, 0 < μ.w e → maj (shift c (L c e)) = maj c) ∧
      π.bind (fun c => μ.map (fun e => shift c (L c e))) = Law.uniform _ := by
  choose L hl hsafe using majority_basis ho
  have hc := close_of_atom μ (zeros ι) (fun c e => shift c (L c e))
    (fun c => by dsimp only; rw [(hl c).zero,shift_zeros]) hd (by linarith)
  obtain ⟨π,hπ,hk⟩ := balanced_prior _ hc
  exact ⟨L,π,hl,hπ,fun c e he => hsafe c e (hs e he),hk⟩



def encodeRow (L : Cube ι → Equiv.Perm (Cube ι)) (π : Law (Cube ι))
    (p : BinaryInput ι J) : Law (BinaryInput ι J × Bool) :=
  π.map fun c => (binaryChange (L c) c J p,maj c)

def plantedRows (S : Finset J) (μ : Law (Cube ι)) : Law (BinaryInput ι J) :=
  μ.bind fun e => (Law.uniform (J → Cube ι)).map fun A => (A,shift (columns S A) e)

def cleanRows (S : Finset J) : Law (BinaryInput ι J × Bool) :=
  (Law.uniform (BinaryInput ι J)).map fun p => (p,majorityTarget S p)

/-- The same encoder handles every support, and works on independent uniform
responses as well. Equality here is equality of the full labeled laws. -/
theorem uniform_disjoint_parities (ho : oddSize ι) (μ : Law (Cube ι))
    (hd : (Fintype.card (Cube ι) : ℝ) * (1-μ.w (zeros ι)) < 1/2)
    (hs : ∀ e, 0 < μ.w e → wt e ≤ Fintype.card ι / 64) :
    ∃ (L : Cube ι → Equiv.Perm (Cube ι)) (π : Law (Cube ι)),
      (∀ c, BinaryLinear (L c)) ∧ (∀ c, 0 < π.w c) ∧
      (∀ S : Finset J, (plantedRows S μ).bind (encodeRow L π) = cleanRows S) ∧
      (Law.uniform (BinaryInput ι J)).bind (encodeRow L π) = Law.uniform _ := by
  obtain ⟨L,π,hl,hp,hx,hk⟩ := balanced_majority_prior ho μ hd hs
  let T : Transport (Cube ι) (Cube ι) μ maj := ⟨π,fun c e => shift c (L c e),hk,hx⟩
  refine ⟨L,π,hl,hp,?_,?_⟩
  · intro S
    apply Law.ext_mean
    intro g
    simp only [plantedRows,encodeRow,cleanRows,Law.mean_bind,Law.mean_map,Law.mean_uniform]
    let F := fun (c e : Cube ι) (A : J → Cube ι) =>
      g (binaryChange (L c) c J (A,shift (columns S A) e),maj c)
    let U := Law.uniform (J → Cube ι)
    change μ.mean (fun e => avg (fun A => π.mean (fun c => F c e A))) = _
    have hc (e : Cube ι) : avg (fun A => π.mean (fun c => F c e A)) =
        π.mean (fun c => avg (F c e)) := by
      simpa only [U,Law.mean_uniform] using U.mean_comm π (fun A c => F c e A)
    simp_rw [hc]
    rw [Law.mean_comm μ π (fun e c => avg (F c e))]
    let G (A : J → Cube ι) (y : Cube ι) (b : Bool) := g ((A,shift (columns S A) y),b)
    let p (c _ : Cube ι) : Equiv.Perm (J → Cube ι) := Equiv.piCongrRight fun _ => L c
    refine Eq.trans ?_ ((T.planted p G).trans ?_)
    · apply congrArg π.mean
      funext c
      apply congrArg μ.mean
      funext e
      apply congrArg avg
      funext A
      unfold F
      rw [transformed_equation S _ (hl c)]
      rfl
    · rw [avg_prod]
      apply congrArg avg
      funext A
      let p' : Equiv.Perm (Cube ι) := Function.Involutive.toPerm _
        (shift_involutive (columns S A))
      apply avg_equiv p'
      intro y
      change g ((A,shift (columns S A) y),maj y) =
        g ((A,shift y (columns S A)),majorityTarget S (A,shift y (columns S A)))
      rw [shift_comm y,target_id]
  · apply Law.ext_mean
    intro g
    let U := Law.uniform (BinaryInput ι J)
    let P := fun c => binaryChange (L c) c J
    rw [Law.mean_bind]
    simp only [encodeRow,Law.mean_map]
    rw [Law.mean_comm]
    simp only [Law.mean_uniform]
    exact (T.null (maj_balance ho) P (fun x b => g (x,b))).trans (avg_prod g).symm

end Juntas
