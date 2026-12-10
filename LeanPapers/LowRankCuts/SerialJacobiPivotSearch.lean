import LeanPapers.LowRankCuts.SerialJacobiMatrixProducts

/-! Row-major bit storage and a forward maximum-pivot scan. The saved
best value is kept in a fixed-width fraction instead of rereading the
matrix for each comparison. -/

namespace LeanPapers.LowRankCuts

def jacobiMatrixPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map (i, ·)

theorem jacobiMatrixPairs_length (m : ℕ) : (jacobiMatrixPairs m).length = m*m := by
  have aux (is : List (Fin m)) :
      (is.flatMap fun i => (List.finRange m).map (i, ·)).length = is.length*m := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,ih,List.length_cons,
        Nat.succ_mul]
      omega
  simp [jacobiMatrixPairs,aux]

theorem jacobiMatrixPairs_offDiagonal (m : ℕ) :
    (jacobiMatrixPairs m).filter (fun p => p.1 ≠ p.2) = offDiagonalPairs m := by
  simp only [jacobiMatrixPairs,offDiagonalPairs,List.filter_flatMap,List.filter_map]
  rfl

theorem mem_jacobiMatrixPairs {m : ℕ} (p : Fin m × Fin m) : p ∈ jacobiMatrixPairs m := by
  exact List.mem_flatMap.mpr ⟨p.1,by simp,List.mem_map.mpr ⟨p.2,by simp,Prod.eta _⟩⟩

private def packScalarSequence {X : Type*} {w : ℕ} (read : X → BinaryFraction w) (keys : List X) :
    List Bool :=
  encodeRegisterStore (keys.map (fun p => .scalar (read p)))

private theorem packScalarSequence_cons {X : Type*} {w : ℕ} (read : X → BinaryFraction w)
    (x : X) (keys : List X) : packScalarSequence read (x::keys) =
      encodeRegisterCell (.scalar (read x)) ++ packScalarSequence read keys := rfl

private theorem packScalarSequence_length {X : Type*} {w : ℕ}
    (read : X → BinaryFraction w) (keys : List X) :
    (packScalarSequence read keys).length = keys.length*registerCellWidth w := by
  simp [packScalarSequence]

def serialJacobiMatrixTape {m w : ℕ} (A : BinaryMatrix m m w) : List Bool :=
  packScalarSequence (fun p : Fin m × Fin m => A p.1 p.2) (jacobiMatrixPairs m)

theorem serialJacobiMatrixTape_length {m w : ℕ} (A : BinaryMatrix m m w) :
    (serialJacobiMatrixTape A).length = m*m*registerCellWidth w := by
  rw [serialJacobiMatrixTape,packScalarSequence_length,jacobiMatrixPairs_length]

structure SerialPivotSearchWork (X : Type*) where
  arithmetic : BinaryWork (Option X)
  readBits : ℕ

private def scanPivotTape {X : Type*} (w : ℕ) (keep : X → Bool) :
    List X → List Bool → Option (X × BinaryFraction w) → SerialPivotSearchWork X
  | [], _, best => ⟨⟨best.map Prod.fst,0⟩,0⟩
  | x::keys, tape, best =>
    let head := serialReadRegisterHead w tape
    match head.value with
    | some (.scalar value,rest) =>
      if keep x then
        let score := value.absolute
        match best with
        | none =>
          let out := scanPivotTape w keep keys rest (some (x,score))
          ⟨out.arithmetic,head.scanned+out.readBits⟩
        | some (old,oldScore) =>
          let cmp := binaryFractionLt oldScore score
          let out := scanPivotTape w keep keys rest (if cmp.value then some (x,score) else some (old,oldScore))
          ⟨⟨out.arithmetic.value,cmp.gates+out.arithmetic.gates⟩,head.scanned+out.readBits⟩
      else
        let out := scanPivotTape w keep keys rest best
        ⟨out.arithmetic,head.scanned+out.readBits⟩
    | _ => ⟨⟨none,0⟩,head.scanned⟩

private theorem scanPivotTape_spec {X : Type*} {w : ℕ} (read : X → BinaryFraction w) (keep : X → Bool)
    (keys : List X) (best : Option (X × BinaryFraction w))
    (hBest : ∀ p v, best = some (p,v) → v = (read p).absolute) :
    let out := scanPivotTape w keep keys (packScalarSequence read keys) best
    out.arithmetic = binaryArgmax (fun p => (read p).absolute) (keys.filter keep) (best.map Prod.fst) ∧
      out.readBits = keys.length*registerCellWidth w := by
  induction keys generalizing best with
  | nil => simp [scanPivotTape,binaryArgmax]
  | cons x keys ih =>
    have hRead : serialReadRegisterHead w (packScalarSequence read (x::keys)) =
        ⟨some (.scalar (read x),packScalarSequence read keys),registerCellWidth w⟩ := by
      rw [packScalarSequence_cons,serialReadRegisterHead_encode]
    cases hk : keep x with
    | false =>
      obtain ⟨ho,hb⟩ := ih best hBest
      simp only [scanPivotTape,hRead,hk,Bool.false_eq_true,if_false,List.filter_cons,List.length_cons]
      exact ⟨ho,by rw [hb,Nat.succ_mul,Nat.add_comm]⟩
    | true =>
      cases best with
      | none =>
        obtain ⟨ho,hb⟩ := ih (some (x,(read x).absolute)) (fun p v he => by
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
          rfl)
        simp only [scanPivotTape,hRead,hk,if_true,List.filter_cons,Option.map_none,binaryArgmax,
          List.length_cons]
        exact ⟨ho,by rw [hb,Nat.succ_mul,Nat.add_comm]⟩
      | some old =>
        obtain ⟨y,v⟩ := old
        have hv : v = (read y).absolute := hBest y v rfl
        subst v
        let cmp := binaryFractionLt (read y).absolute (read x).absolute
        have hc : binaryFractionLt (read y).absolute (read x).absolute = cmp := rfl
        cases hC : cmp.value with
        | false =>
          obtain ⟨ho,hb⟩ := ih (some (y,(read y).absolute)) hBest
          simp only [scanPivotTape,hRead,hk,if_true,List.filter_cons,Option.map_some,binaryArgmax,
            hc,hC,Bool.false_eq_true,if_false,List.length_cons,ho]
          exact ⟨True.intro,by rw [hb,Nat.succ_mul,Nat.add_comm]⟩
        | true =>
          obtain ⟨ho,hb⟩ := ih (some (x,(read x).absolute)) (fun p v he => by
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
            rfl)
          simp only [scanPivotTape,hRead,hk,if_true,List.filter_cons,Option.map_some,binaryArgmax,
            hc,hC,List.length_cons,ho]
          exact ⟨True.intro,by rw [hb,Nat.succ_mul,Nat.add_comm]⟩

/-- Scan a dense matrix tape once, comparing exactly the off-diagonal
cells and preserving the original first-maximizer tie rule. -/
def serialLargestPivot (m w : ℕ) (tape : List Bool) :
    SerialPivotSearchWork (Fin m × Fin m) :=
  scanPivotTape w (fun p : Fin m × Fin m => decide (p.1 ≠ p.2)) (jacobiMatrixPairs m) tape none

theorem serialLargestPivot_spec {m w : ℕ} (A : BinaryMatrix m m w) :
    let out := serialLargestPivot m w (serialJacobiMatrixTape A)
    out.arithmetic = binaryLargestPivot A ∧ out.readBits = (serialJacobiMatrixTape A).length := by
  have h := scanPivotTape_spec (fun p : Fin m × Fin m => A p.1 p.2)
    (fun p => decide (p.1 ≠ p.2)) (jacobiMatrixPairs m) none (by simp)
  simpa only [serialLargestPivot,serialJacobiMatrixTape,jacobiMatrixPairs_offDiagonal,
    Option.map_none,binaryLargestPivot,packScalarSequence_length] using h

private def scanPackedEntry {X : Type*} [DecidableEq X] (w : ℕ) (target : X) :
    List X → List Bool → SerialAccess (Option (BinaryFraction w))
  | [], _ => ⟨none,0⟩
  | key::keys, tape =>
    let head := serialReadRegisterHead w tape
    match head.value with
    | some (.scalar v,rest) =>
      if key = target then ⟨some v,head.scanned⟩
      else
        let out := scanPackedEntry w target keys rest
        ⟨out.value,head.scanned+out.scanned⟩
    | _ => ⟨none,head.scanned⟩

private theorem scanPackedEntry_spec {X : Type*} [DecidableEq X] {w : ℕ}
    (read : X → BinaryFraction w) (keys : List X) (target : X) :
    let out := scanPackedEntry w target keys (packScalarSequence read keys)
    out.value = (if target ∈ keys then some (read target) else none) ∧
      out.scanned ≤ (packScalarSequence read keys).length := by
  induction keys with
  | nil => simp [scanPackedEntry]
  | cons key keys ih =>
    have hRead : serialReadRegisterHead w (packScalarSequence read (key::keys)) =
        ⟨some (.scalar (read key),packScalarSequence read keys),registerCellWidth w⟩ := by
      rw [packScalarSequence_cons,serialReadRegisterHead_encode]
    by_cases he : key = target
    · subst key
      have heq : scanPackedEntry w target (target::keys) (packScalarSequence read (target::keys)) =
          ⟨some (read target),registerCellWidth w⟩ := by simp [scanPackedEntry,hRead]
      rw [heq,if_pos (List.mem_cons_self),packScalarSequence_length,List.length_cons,Nat.succ_mul]
      exact ⟨rfl,Nat.le_add_left _ _⟩
    · obtain ⟨hv,hb⟩ := ih
      simp only [scanPackedEntry,hRead,if_neg he,List.mem_cons,Ne.symm he,false_or,
        packScalarSequence_length,List.length_cons,Nat.succ_mul]
      refine ⟨hv,?_⟩
      rw [packScalarSequence_length] at hb
      omega

/-- A requested coefficient is obtained by a safe forward tape scan. -/
def serialJacobiMatrixRead {m w : ℕ} (row col : Fin m) (tape : List Bool) :
    SerialAccess (Option (BinaryFraction w)) :=
  scanPackedEntry w (row,col) (jacobiMatrixPairs m) tape

theorem serialJacobiMatrixRead_spec {m w : ℕ} (A : BinaryMatrix m m w) (row col : Fin m) :
    let out := serialJacobiMatrixRead row col (serialJacobiMatrixTape A)
    out.value = some (A row col) ∧ out.scanned ≤ (serialJacobiMatrixTape A).length := by
  have h := scanPackedEntry_spec (fun p : Fin m × Fin m => A p.1 p.2) (jacobiMatrixPairs m) (row,col)
  simpa only [serialJacobiMatrixRead,serialJacobiMatrixTape,if_pos (mem_jacobiMatrixPairs (row,col))] using h

end LeanPapers.LowRankCuts
