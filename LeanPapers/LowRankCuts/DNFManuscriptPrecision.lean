import LeanPapers.LowRankCuts.DNFFullSerialConfidence
import LeanPapers.LowRankCuts.DNFQueryAsymptotics

/-! Theorem 1.2 at the stated external precision. The actual arithmetic
budget includes the size of the dyadic encoding of the accuracy. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

def dnfDyadicAccuracy (p : ℕ) : ℚ := ((2 ^ p : ℕ) : ℚ)⁻¹

/-- This normalization is computable on a rational input. -/
def dnfEncodedAccuracy (ε : ℚ) : ℚ :=
  dnfDyadicAccuracy (Nat.clog 2 ⌈ε⁻¹⌉₊)

theorem dnfDyadicAccuracy_wordBits (p : ℕ) : rationalWordBits (dnfDyadicAccuracy p) = p + 2 := by
  have hp : 0 < 2 ^ p := pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [rationalWordBits, dnfDyadicAccuracy, Rat.inv_natCast_den_of_pos hp, Rat.inv_natCast_num]
  rw [Int.sign_natCast_of_ne_zero hp.ne']
  change unsignedBits 1 + unsignedBits (2 ^ p) = p + 2
  unfold unsignedBits
  rw [Nat.log_pow (by decide : 1 < (2 : ℕ)) p]
  rw [Nat.log_one_right]
  omega

private theorem dnfDyadicAccuracy_cast (p : ℕ) : (dnfDyadicAccuracy p : ℝ) = ((2 : ℝ)^p)⁻¹ := by
  simp [dnfDyadicAccuracy]

/-- Rounding down gives a dyadic accuracy within a factor two of the request. -/
theorem dnfDyadicAccuracy_rounding {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let p := Nat.clog 2 ⌈ε⁻¹⌉₊
    ε/2 ≤ (dnfDyadicAccuracy p : ℝ) ∧ (dnfDyadicAccuracy p : ℝ) ≤ ε := by
  let m := ⌈ε⁻¹⌉₊
  let p := Nat.clog 2 m
  have hlarge : 1 < ε⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hε).mpr (by linarith)
  have hm : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast hlarge)
  have hp : 0 < p := Nat.clog_pos (by decide) hm
  have hlo : ε⁻¹ ≤ (2:ℝ)^p := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) m)
  have hlt : (2 ^ (p-1) : ℕ) < m := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have hlt' : (2:ℝ)^(p-1) < ε⁻¹ := by exact_mod_cast (Nat.lt_ceil.mp hlt : ((2 ^ (p-1) : ℕ) : ℝ) < ε⁻¹)
  have hhi : (2:ℝ)^p ≤ 2*ε⁻¹ := by
    rw [show p = p-1+1 by omega, pow_succ]
    linarith
  change ε/2 ≤ (dnfDyadicAccuracy p : ℝ) ∧ (dnfDyadicAccuracy p : ℝ) ≤ ε
  rw [dnfDyadicAccuracy_cast]
  refine ⟨?_, ?_⟩
  · have h := inv_anti₀ (by positivity : 0 < (2:ℝ)^p) hhi
    simpa [mul_inv, div_eq_mul_inv, mul_comm] using h
  · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hε) hlo

theorem dnfEncodedAccuracy_spec {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ε/2 ≤ dnfEncodedAccuracy ε ∧ dnfEncodedAccuracy ε ≤ ε ∧
      rationalWordBits (dnfEncodedAccuracy ε) = Nat.clog 2 ⌈ε⁻¹⌉₊ + 2 := by
  have he : ⌈(ε : ℝ)⁻¹⌉₊ = ⌈ε⁻¹⌉₊ := by
    rw [← Rat.cast_inv]
    apply le_antisymm <;> apply Nat.ceil_le.mpr
    · exact_mod_cast (Nat.le_ceil ε⁻¹)
    · exact_mod_cast (Nat.le_ceil ((ε⁻¹ : ℚ) : ℝ))
  have h := dnfDyadicAccuracy_rounding (show 0 < (ε:ℝ) by exact_mod_cast hε)
    (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hε')
  dsimp only at h
  rw [he] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2, dnfDyadicAccuracy_wordBits _⟩

noncomputable def dnfManuscriptExponent (n s k : ℕ) (ε : ℝ) : ℝ :=
  1 + (k : ℝ) + Real.log (2/ε)^2 + Real.log ((s:ℝ)+1) + Real.log ((n:ℝ)+1)

private theorem dnfDyadicAccuracy_div_eight (p : ℕ) :
    dnfDyadicAccuracy p / 8 = dnfDyadicAccuracy (p+3) := by
  simp only [dnfDyadicAccuracy, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  norm_num
  ring

private theorem dnfDyadicAccuracy_logPrecision (p : ℕ) :
    rationalDNFLogPrecision (dnfDyadicAccuracy p) = p+1 := by
  unfold rationalDNFLogPrecision dnfDyadicAccuracy rationalDyadicLogCap
  rw [one_div, inv_inv, Nat.ceil_natCast, Nat.log_pow (by decide : 1 < (2 : ℕ))]

theorem dnfDyadicAccuracy_scale_le (n s k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let p := Nat.clog 2 ⌈ε⁻¹⌉₊
    (dnfBinaryScale ⟨n, s, k, dnfDyadicAccuracy p/8, by unfold dnfDyadicAccuracy; positivity⟩ : ℝ) ≤
      80 * dnfManuscriptExponent n s k ε := by
  let p := Nat.clog 2 ⌈ε⁻¹⌉₊
  let L := Real.log (2/ε)
  have hr := (dnfDyadicAccuracy_rounding hε hε').1
  change ε/2 ≤ (dnfDyadicAccuracy p : ℝ) at hr
  have hpPow : (2:ℝ)^p ≤ 2/ε := by
    rw [dnfDyadicAccuracy_cast] at hr
    apply (le_div_iff₀ hε).mpr
    have h := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp
      (show ε / 2 ≤ 1 / (2 : ℝ)^p by simpa only [one_div] using hr)
    nlinarith only [h]
  have hplog : (p:ℝ) * Real.log 2 ≤ L := by
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^p) hpPow
    simpa only [Real.log_pow] using h
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hp : (p:ℝ) ≤ 2*L := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (Nat.cast_nonneg p)
    linarith
  have hslog : (dnfWidthInputLog s : ℝ) ≤ 2 + 2*Real.log ((s:ℝ)+1) := by
    unfold dnfWidthInputLog
    have h := rationalDyadicLogCap_le_logarithmic (q := (s:ℚ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using h
  have hnlog : (rationalDyadicLogCap ((n:ℚ)+1) : ℝ) ≤ 2 + 2*Real.log ((n:ℝ)+1) := by
    have h := rationalDyadicLogCap_le_logarithmic (q := (n:ℚ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using h
  have hs' : 0 ≤ Real.log ((s:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hn' : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hpsq : ((p:ℝ)+4)^2 ≤ (2*L+4)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  let x : DNFResourceInput := ⟨n,s,k,dnfDyadicAccuracy p/8, by unfold dnfDyadicAccuracy; positivity⟩
  have hbase := dnfResourceScale_le n s k (dnfDyadicAccuracy p/8)
  have he : rationalDNFLogPrecision (dnfDyadicAccuracy p/8) = p+3+1 := by
    rw [dnfDyadicAccuracy_div_eight, dnfDyadicAccuracy_logPrecision]
  rw [he] at hbase
  have hword : unsignedBits (rationalWordBits x.edge) ≤ p+7 := by
    change unsignedBits (rationalWordBits (dnfDyadicAccuracy p/8)) ≤ _
    rw [dnfDyadicAccuracy_div_eight,dnfDyadicAccuracy_wordBits]
    unfold unsignedBits
    have h := Nat.log_le_self 2 (p+3+2)
    omega
  have htot : dnfBinaryScale x ≤
      2*(p+3+1)^2+4*(k+dnfWidthInputLog s+1)+rationalDyadicLogCap ((n:ℚ)+1)+(p+7) :=
    Nat.add_le_add hbase hword
  change (dnfBinaryScale x : ℝ) ≤ _
  apply le_trans (Nat.cast_le.mpr htot)
  unfold dnfManuscriptExponent
  push_cast
  change _ ≤ 80 * (1 + (k:ℝ) + L^2 + Real.log ((s:ℝ)+1) + Real.log ((n:ℝ)+1))
  nlinarith only [hpsq, hp, hslog, hnlog, hs', hn', hL, sq_nonneg (L-1), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- On the zero-dimensional cube, a single membership request learns the
unique value, and the stored answer is the entire prediction program. -/
def dnfZeroDimensionalTraining (f : Cube (Fin 0) → Bool) :
    BinaryWork (Cube (Fin 0) → BinaryWork ℝ) :=
  let value := (binaryMembershipRequest (cubeMembershipPort f) (Fin.elim0 : Cube (Fin 0))).answer
  ⟨fun _ => ⟨bitValue value,1⟩, 2⟩

theorem dnfZeroDimensionalTraining_spec (f : Cube (Fin 0) → Bool) (s r k : ℕ) :
    let tr := dnfZeroDimensionalTraining f
    tr.gates = 2 ∧ (∀ x, (tr.value x).gates = 1) ∧
      signedError (bitValue ∘ f) (fun x => (tr.value x).value) ≤
        sInf (signedError (bitValue ∘ f) '' boundedReadClass 0 s r k) := by
  let tr := dnfZeroDimensionalTraining f
  have hval : ∀ x, (tr.value x).value = bitValue (f x) := by
    intro x
    have he : (Fin.elim0 : Cube (Fin 0)) = x := Subsingleton.elim _ _
    simp only [tr,dnfZeroDimensionalTraining,binaryMembershipRequest,cubeMembershipPort_agrees,he]
  have hl : IsSigned (bitValue ∘ f) := by
    intro x
    change bitValue (f x) = 1 ∨ bitValue (f x) = -1
    cases f x <;> simp [bitValue]
  refine ⟨rfl,fun _ => rfl,?_⟩
  change signedError (bitValue ∘ f) (fun x => (tr.value x).value) ≤ _
  rw [show (fun x => (tr.value x).value) = bitValue ∘ f from funext hval,
    signedError_eq_disagreement hl hl]
  have hz : disagreement (bitValue ∘ f) (bitValue ∘ f) = 0 := by simp [disagreement,average]
  rw [hz]
  apply Real.sInf_nonneg
  rintro y ⟨g,⟨m,_,terms,head,_,_,rfl⟩,rfl⟩
  rw [signedError_eq_disagreement hl]
  · exact average_nonneg (fun _ => by split_ifs <;> norm_num)
  · intro z
    classical
    unfold dnfSign
    split <;> simp

/-- A finite fair-bit input interface, with a costed standalone prediction after
acceptance. The real value of a prediction is its mathematical interpretation. -/
structure DNFSerialProgram (n : ℕ) where
  tapeWidth : ℕ
  run : Cube (Fin tapeWidth) → BinaryWork (Option (Cube (Fin n) → BinaryWork ℝ))

noncomputable def dnfManuscriptProgram (s r k p : ℕ) :
    (n : ℕ) → (Cube (Fin n) → Bool) → DNFSerialProgram n
  | 0, f => ⟨0, fun _ =>
      let out := dnfZeroDimensionalTraining f
      ⟨some out.value, out.gates⟩⟩
  | n+1, f =>
    let ε := dnfDyadicAccuracy p
    let cap := dnfFairTrainingCap n s r k ε 5
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    ⟨codec.width, fun bits =>
      let out := dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)
      ⟨out.value.map (fun model x => ⟨((model x).value.interpret : ℝ), (model x).gates⟩),
        out.gates⟩⟩

private theorem dnfBinaryBudget_exp (c n s k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let p := Nat.clog 2 ⌈ε⁻¹⌉₊
    let x : DNFResourceInput := ⟨n,s,k,dnfDyadicAccuracy p/8,by unfold dnfDyadicAccuracy; positivity⟩
    ((2 ^ (c*dnfBinaryScale x) : ℕ) : ℝ) ≤
      Real.exp (80*(c:ℝ)*dnfManuscriptExponent n s k ε) := by
  let p := Nat.clog 2 ⌈ε⁻¹⌉₊
  let x : DNFResourceInput := ⟨n,s,k,dnfDyadicAccuracy p/8,by unfold dnfDyadicAccuracy; positivity⟩
  change ((2 ^ (c*dnfBinaryScale x) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hscale : (dnfBinaryScale x : ℝ) ≤ _ :=
    dnfDyadicAccuracy_scale_le n s k hε hε'
  have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hc : 0 ≤ (c : ℝ) * dnfBinaryScale x := by positivity
  push_cast
  calc
    (c:ℝ) * dnfBinaryScale x * Real.log 2 ≤ (c:ℝ) * dnfBinaryScale x := mul_le_of_le_one_right hc hlog
    _ ≤ (c:ℝ) * (80 * dnfManuscriptExponent n s k ε) :=
      mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
private theorem dnfFullSerialTraining_predictionCost (n s r k : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool)
    (cap : ℕ) (bits : Cube (Fin (dnfFairTrainingCodec(n,s,r,k,ε,cap)).width)) :
    let x : DNFResourceInput := ⟨n+1,s,k,ε/8,by positivity⟩
    ∀ model, (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).value = some model →
      ∀ y, (model y).gates ≤ dnfBinaryPredictGates r x := by
  let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
  let sampler := dnfFairTrainingSampler(n,s,r,k,ε,cap)
  let run := fun t : RationalDNFTrainingTape n s r k ε =>
    binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,t)
  have he := (dnfFullSerialTraining_extra n s r k ε cap f bits).value
  change (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).value =
    (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) bits).value at he
  have hv := congrArg BinaryWork.value
    (binaryTrainFromSerialTape_load codec.equiv (trainAcceptedSource sampler run) bits)
  have hv' := he.trans (hv.trans (trainAcceptedSource_value sampler run (codec.equiv.symm bits)))
  intro x model hmodel
  rw [hmodel] at hv'
  cases ht : sampler (codec.equiv.symm bits) with
  | none => simp [ht] at hv'
  | some t =>
    rw [ht, Option.map_some, Option.some.injEq] at hv'
    subst model
    intro y
    exact ((binaryDNFAgnosticWithOracleTransfers_spec n s r k hε hε' f t).2 y).2.2

private theorem optionMap_accepts {A B : Type} (v : Option A) (f : A → B)
    {P : A → Prop} {Q : B → Prop} (h : ∀ x, P x → Q (f x)) :
    v.elim False P → (v.map f).elim False Q := by
  cases v with
  | none => exact False.elim
  | some x => exact h x

set_option maxHeartbeats 1800000 in
/-- Theorem 1.2. Rounding the requested precision down to a dyadic value
keeps the full serial training and evaluation costs within the original
exponent, including the normalized parameter's encoding. The empty cube
uses the single-query constant branch. -/
theorem boundedReadDNF_serial_manuscript (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n s k : ℕ) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1/2) (f : Cube (Fin n) → Bool),
      let p := Nat.clog 2 ⌈ε⁻¹⌉₊
      let program := dnfManuscriptProgram s r k p n f
      let budget := Real.exp (C * dnfManuscriptExponent n s k ε)
      ((2/3 : ℝ) ≤ eventMass (fun bits : Cube (Fin program.tapeWidth) =>
        (program.run bits).value.elim False (fun model =>
          signedError (bitValue ∘ f) (fun x => (model x).value) ≤
            sInf (signedError (bitValue ∘ f) '' boundedReadClass n s r k) + ε))) ∧
      (∀ bits, ((program.run bits).gates : ℝ) ≤ budget) ∧
      (∀ bits model, (program.run bits).value = some model → ∀ x, ((model x).gates : ℝ) ≤ budget) := by
  obtain ⟨ct,ht⟩ := dnfFullSerialTraining_quasipolynomial r 5
  obtain ⟨cp,hp⟩ := (dnfBinaryPredictGates_growth r).cap
  let C := 80*((ct:ℝ)+cp+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n s k ε hε hε' f
  have hE : 1 ≤ dnfManuscriptExponent n s k ε := by
    have hn : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hs : 0 ≤ Real.log ((s:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold dnfManuscriptExponent
    linarith only [hn, hs, sq_nonneg (Real.log (2/ε)), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  let p := Nat.clog 2 ⌈ε⁻¹⌉₊
  let δ := dnfDyadicAccuracy p
  have hδ : 0 < δ := by unfold δ dnfDyadicAccuracy; positivity
  have hδle : (δ : ℝ) ≤ ε := (dnfDyadicAccuracy_rounding hε hε').2
  have hδ' : δ < 1/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hδle.trans_lt hε'
  have hbit (b : Bool) : (rationalBit b : ℝ) = bitValue b := by
    cases b <;> norm_num [rationalBit, bitValue]
  have hcarry (d : ℕ) (hd : 80*(d:ℝ) ≤ C) :
      Real.exp (80*(d:ℝ)*dnfManuscriptExponent n s k ε) ≤
        Real.exp (C*dnfManuscriptExponent n s k ε) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by linarith))
  cases n with
  | zero =>
    dsimp only [dnfManuscriptProgram, Option.elim_some]
    have hgood := (dnfZeroDimensionalTraining_spec f s r k).2.2
    have hsmall : (2:ℝ) ≤ Real.exp (C * dnfManuscriptExponent 0 s k ε) := by
      have hC' : 1 ≤ C := by dsimp [C]; linarith [(Nat.cast_nonneg ct : (0:ℝ) ≤ ct), (Nat.cast_nonneg cp : (0:ℝ) ≤ cp)]
      have hmul := mul_le_mul_of_nonneg_left hE hC.le
      have h := Real.add_one_le_exp (C * dnfManuscriptExponent 0 s k ε)
      nlinarith only [hC',hmul,h]
    refine ⟨?_, ?_, ?_⟩
    · have hh := hgood.trans (le_add_of_nonneg_right hε.le)
      unfold eventMass indicator
      simp only [if_pos hh, average_const]
      norm_num
    · exact fun _ => hsmall
    · intro _ model hmodel y
      cases hmodel
      simp only [dnfZeroDimensionalTraining, Nat.cast_one]
      exact (by norm_num : (1:ℝ) ≤ 2).trans hsmall
  | succ n =>
    let cap := dnfFairTrainingCap n s r k δ 5
    let codec := dnfFairTrainingCodec(n,s,r,k,δ,cap)
    let run (bits : Cube (Fin codec.width)) := dnfFullSerialTraining(n,s,r,k,δ,cap,f,bits)
    let spec := dnfManuscriptExponent (n+1) s k ε
    let x : DNFResourceInput := ⟨n+1,s,k,δ/8,by positivity⟩
    have hrisks := dnfFullSerialTraining_probability_two_thirds n s r k hr hδ hδ' f
    have hlabels : realCast (rationalBit ∘ f) = bitValue ∘ f := funext (fun z => hbit (f z))
    have htrain (bits : Cube (Fin codec.width)) : ((run bits).gates : ℝ) ≤ Real.exp (C * spec) :=
      ((Nat.cast_le.mpr (ht n s k δ hδ hδ' f bits)).trans
        (dnfBinaryBudget_exp ct (n+1) s k hε hε')).trans
        (hcarry ct (by dsimp [C]; linarith [(Nat.cast_nonneg cp : (0:ℝ) ≤ cp)]))
    refine ⟨?_, htrain, ?_⟩
    · apply hrisks.trans (eventMass_mono ?_)
      intro bits hgood
      unfold dnfManuscriptProgram
      dsimp only
      refine optionMap_accepts (run bits).value
        (fun m (z : Cube (Fin (n+1))) => (⟨((m z).value.interpret : ℝ), (m z).gates⟩ : BinaryWork ℝ))
        (P := fun model =>
          signedError (realCast (rationalBit ∘ f)) (realCast (fun x => (model x).value.interpret)) ≤
            sInf (signedError (realCast (rationalBit ∘ f)) '' boundedReadClass (n+1) s r k) + (δ : ℝ))
        (Q := fun model =>
          signedError (bitValue ∘ f) (fun x => (model x).value) ≤
            sInf (signedError (bitValue ∘ f) '' boundedReadClass (n+1) s r k) + ε) ?_ ?_
      · intro model hmodel
        dsimp only at hmodel ⊢
        rw [hlabels] at hmodel
        unfold realCast at hmodel
        linarith only [hmodel, hδle]
      · have happly : (dnfFullSerialTraining(n,s,r,k,δ,cap,f,bits)).value = (run bits).value := rfl
        rw [happly] at hgood
        cases hs : (run bits).value with
        | none => simp [hs] at hgood
        | some result => simpa only [hs, Option.elim_some] using hgood
    · intro bits model hmodel y
      change (run bits).value.map
        (fun m (z : Cube (Fin (n+1))) => (⟨((m z).value.interpret : ℝ), (m z).gates⟩ : BinaryWork ℝ)) = some model at hmodel
      cases hs : (run bits).value with
      | none => simp [hs] at hmodel
      | some m =>
        rw [hs, Option.map_some, Option.some.injEq] at hmodel
        subst model
        have hgate := dnfFullSerialTraining_predictionCost n s r k hδ hδ' f cap bits m hs y
        exact ((Nat.cast_le.mpr (hgate.trans (hp x))).trans
          (dnfBinaryBudget_exp cp (n+1) s k hε hε')).trans
          (hcarry cp (by dsimp [C]; linarith [(Nat.cast_nonneg ct : (0:ℝ) ≤ ct)]))

end LeanPapers.LowRankCuts

