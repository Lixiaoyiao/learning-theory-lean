import LeanPapers.LowRankCuts.ReadDNF

/-! Unrestricted size-bounded DNF comparators and a finite representation. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

def smallDNFClass (I : Type*) (s : ℕ) : Set (Cube I → ℝ) :=
  {c | ∃ m ≤ s, ∃ T : Fin m → Conjunction I, c = dnfSign Finset.univ (fun i => (T i).holds)}

theorem smallDNFClass_isSigned {I : Type*} {s : ℕ} {c : Cube I → ℝ} (hc : c ∈ smallDNFClass I s) :
    IsSigned c := by
  rcases hc with ⟨m,_,T,rfl⟩
  intro z
  unfold dnfSign
  split_ifs <;> simp

theorem smallDNFClass_nonempty (I : Type*) (s : ℕ) : (smallDNFClass I s).Nonempty :=
  ⟨_,0,Nat.zero_le _,Fin.elim0,rfl⟩

abbrev ConjunctionCode (I : Type*) := I → Option Bool

abbrev SmallDNFCode (I : Type*) (s : ℕ) := Fin s → Option (ConjunctionCode I)

def decodeConjunction {I : Type*} [Fintype I] (v : ConjunctionCode I) : Conjunction I :=
  ⟨Finset.univ.filter (fun i => (v i).isSome),fun i => (v i).getD false⟩

def encodeConjunction {I : Type*} (c : Conjunction I) : ConjunctionCode I :=
  fun i => if i ∈ c.support then some (c.value i) else none

theorem decode_encodeConjunction_holds {I : Type*} [Fintype I] (c : Conjunction I) (x : Cube I) :
    (decodeConjunction (encodeConjunction c)).holds x ↔ c.holds x := by
  have h (i : I) : i ∈ (decodeConjunction (encodeConjunction c)).support ↔ i ∈ c.support := by
    by_cases hi : i ∈ c.support <;> simp [decodeConjunction,encodeConjunction,hi]
  constructor
  · intro hx i hi
    simpa [decodeConjunction,encodeConjunction,hi] using hx i ((h i).2 hi)
  · intro hx i hi
    have hi' := (h i).1 hi
    simpa [decodeConjunction,encodeConjunction,hi'] using hx i hi'

def decodeSmallDNF {I : Type*} [Fintype I] {s : ℕ} (w : SmallDNFCode I s) : Cube I → ℝ :=
  dnfSign Finset.univ (fun i x => ∃ t, w i = some t ∧ (decodeConjunction t).holds x)

theorem decodeSmallDNF_isSigned {I : Type*} [Fintype I] {s : ℕ} (w : SmallDNFCode I s) :
    IsSigned (decodeSmallDNF w) := by
  intro x
  unfold decodeSmallDNF dnfSign
  split_ifs <;> simp

theorem smallDNF_has_code {I : Type*} [Fintype I] {s : ℕ} {c : Cube I → ℝ}
    (hc : c ∈ smallDNFClass I s) : ∃ w : SmallDNFCode I s, decodeSmallDNF w = c := by
  rcases hc with ⟨m,hm,T,rfl⟩
  let w (i : Fin s) := if hi : i.val < m then some (encodeConjunction (T ⟨i.val,hi⟩)) else none
  refine ⟨w,funext fun x => ?_⟩
  have h : (∃ i : Fin s, ∃ t, w i = some t ∧ (decodeConjunction t).holds x) ↔
      ∃ i : Fin m, (T i).holds x := by
    constructor
    · rintro ⟨i,t,ht,hx⟩
      dsimp only [w] at ht
      split at ht
      · rename_i hi
        obtain rfl := Option.some.inj ht
        exact ⟨⟨i.val,hi⟩,(decode_encodeConjunction_holds _ x).1 hx⟩
      · simp at ht
    · rintro ⟨i,hi⟩
      exact ⟨Fin.castLE hm i,encodeConjunction (T i),dif_pos i.isLt,
        (decode_encodeConjunction_holds _ x).2 hi⟩
  simp only [decodeSmallDNF,dnfSign,Finset.mem_univ,true_and,h]

theorem smallDNFCode_card (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    Fintype.card (SmallDNFCode I s) = (3^Fintype.card I+1)^s := by
  simp [SmallDNFCode,ConjunctionCode]

end

end LeanPapers.LowRankCuts
