import LeanPapers.LowRankCuts.BinarySpectralLabelTable

/-! A sequential scan through fixed-width query records and one-bit labels. -/

namespace LeanPapers.LowRankCuts

/-- Compare two bit streams, consuming one tape cell for every key bit read.
A short record leaves no remaining tape. -/
structure PackedKeyRead where
  remaining : List Bool
  equal : Bool
  comparedBits : ℕ

def packedKeyRead : List Bool → List Bool → PackedKeyRead
  | [], tape => ⟨tape, true, 0⟩
  | _ :: _, [] => ⟨[], false, 0⟩
  | k :: key, b :: tape =>
    let z := packedKeyRead key tape
    ⟨z.remaining, (k == b) && z.equal, z.comparedBits + 1⟩

theorem packedKeyRead_record (key stored tail : List Bool) (h : key.length = stored.length) :
    packedKeyRead key (stored ++ tail) = ⟨tail, decide (key = stored), key.length⟩ := by
  induction key generalizing stored with
  | nil =>
    cases stored with
    | nil => rfl
    | cons b bs => simp at h
  | cons k key ih =>
    cases stored with
    | nil => simp at h
    | cons b stored =>
      have hlen : key.length = stored.length := by simpa only [List.length_cons, Nat.succ.injEq] using h
      have hrec := ih stored hlen
      by_cases hb : k = b
      · subst b
        simp [packedKeyRead, hrec]
      · simp [packedKeyRead, hrec, hb]

/-- The key arm and the tape arm advance in lockstep. A completed record
has one further read for its label. -/
structure LabelScanWork where
  label : Bool
  tapeReads : ℕ
  keyReads : ℕ
  booleanGates : ℕ
  visitedRecords : ℕ

def packedLabelScan (key : List Bool) : ℕ → List Bool → LabelScanWork
  | 0, _ => ⟨false, 0, 0, 0, 0⟩
  | rows+1, tape =>
    let z := packedKeyRead key tape
    match z.remaining with
    | [] => ⟨false, z.comparedBits, z.comparedBits, 3*z.comparedBits, 0⟩
    | label :: tail =>
      let here : LabelScanWork := ⟨label, z.comparedBits+1, z.comparedBits, 3*z.comparedBits, 1⟩
      if z.equal then here else
        let out := packedLabelScan key rows tail
        ⟨out.label, here.tapeReads + out.tapeReads, here.keyReads + out.keyReads,
          here.booleanGates + out.booleanGates, here.visitedRecords + out.visitedRecords⟩

/-- Every stored key is written left to right, immediately followed by its
oracle reply. The list order also specifies the oracle query order. -/
def packedLabelPrefetch {n : ℕ} (f : Cube (Fin n) → Bool) : List (Cube (Fin n)) → List Bool
  | [] => []
  | x :: tail => List.ofFn x ++ (f x :: packedLabelPrefetch f tail)

theorem packedLabelPrefetch_length {n : ℕ} (f : Cube (Fin n) → Bool) (queries : List (Cube (Fin n))) :
    (packedLabelPrefetch f queries).length = queries.length * (n + 1) := by
  induction queries with
  | nil => simp [packedLabelPrefetch]
  | cons x qs ih =>
    simp only [packedLabelPrefetch, List.length_append, List.length_ofFn, List.length_cons, ih, Nat.succ_mul]
    omega

def packedLabelLookup {n : ℕ} (f : Cube (Fin n) → Bool) (queries : List (Cube (Fin n)))
    (x : Cube (Fin n)) : LabelScanWork :=
  packedLabelScan (List.ofFn x) queries.length (packedLabelPrefetch f queries)

theorem packedLabelLookup_spec {n : ℕ} (f : Cube (Fin n) → Bool) (queries : List (Cube (Fin n)))
    (x : Cube (Fin n)) :
    let out := packedLabelLookup f queries x
    (x ∈ queries → out.label = f x) ∧ out.tapeReads ≤ queries.length * (n+1) ∧
      out.keyReads ≤ queries.length * n ∧ out.booleanGates ≤ queries.length * (3*n) ∧
      out.visitedRecords ≤ queries.length := by
  induction queries with
  | nil => simp [packedLabelLookup, packedLabelPrefetch, packedLabelScan]
  | cons y ys ih =>
    have hread := packedKeyRead_record (List.ofFn x) (List.ofFn y) (f y :: packedLabelPrefetch f ys)
      (by simp only [List.length_ofFn])
    have hkey : (List.ofFn x = List.ofFn y) ↔ x = y := by
      exact List.ofFn_inj
    have hb := Nat.le_mul_of_pos_left (n+1) (show 0 < ys.length+1 by omega)
    have hc := Nat.le_mul_of_pos_left n (show 0 < ys.length+1 by omega)
    have hd := Nat.le_mul_of_pos_left (3*n) (show 0 < ys.length+1 by omega)
    by_cases he : x = y
    · subst y
      simp only [packedLabelLookup, List.length_cons, packedLabelPrefetch, packedLabelScan, hread,
        decide_true, List.length_ofFn, if_true]
      exact ⟨fun _ => True.intro, hb, hc, hd, by omega⟩
    · have hk : ¬ List.ofFn x = List.ofFn y := fun e => he (hkey.mp e)
      dsimp only [packedLabelLookup, List.length_cons, packedLabelPrefetch, packedLabelScan]
      rw [hread]
      simp only [hk, decide_false, Bool.false_eq_true, if_false, List.length_ofFn, Nat.succ_mul]
      obtain ⟨ihv, iht, ihk, ihg, ihr⟩ := ih
      refine ⟨fun hx => ihv ((List.mem_cons.mp hx).resolve_left he), ?_, ?_, ?_, ?_⟩
      · change n+1+(packedLabelLookup f ys x).tapeReads ≤ _
        omega
      · change n+(packedLabelLookup f ys x).keyReads ≤ _
        omega
      · have h3 : 0*n+n+n+n = 3*n := by omega
        rw [h3]
        change 3*n+(packedLabelLookup f ys x).booleanGates ≤ _
        omega
      · change 1+(packedLabelLookup f ys x).visitedRecords ≤ _
        omega

/-- The cost of a scan includes source and key reads, the Boolean gates in
the comparison loop, and one direction test per complete row. -/
def LabelScanWork.steps (w : LabelScanWork) : ℕ :=
  w.tapeReads + w.keyReads + w.booleanGates + w.visitedRecords

theorem packedLabelLookup_steps {n : ℕ} (f : Cube (Fin n) → Bool) (queries : List (Cube (Fin n)))
    (x : Cube (Fin n)) :
    (packedLabelLookup f queries x).steps ≤ queries.length * (5*n + 2) := by
  obtain ⟨_, hr, hk, hg, hv⟩ := packedLabelLookup_spec f queries x
  unfold LabelScanWork.steps
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hr hk) hg) hv).trans_eq (by ring)

end LeanPapers.LowRankCuts



