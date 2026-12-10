import LeanPapers.DirectSums.DSSixTripletCircuits
import LeanPapers.DirectSums.DSSixFaceCertificates

/-! Boolean certificate for covering each row of a low-budget slice by
a three-face, after XOR translation of that row to zero. -/

namespace LeanPapers.DirectSums.DS

def sixZeroFaceMask (q : Fin 20) : BitVec 64 :=
  (#[0x00000000000000ff#64, 0x0000000000000f0f#64, 0x00000000000f000f#64, 0x0000000f0000000f#64, 0x0000000000003333#64, 0x0000000000330033#64, 0x0000003300000033#64, 0x0000000003030303#64, 0x0000030300000303#64, 0x0003000300030003#64, 0x0000000000005555#64, 0x0000000000550055#64, 0x0000005500000055#64, 0x0000000005050505#64, 0x0000050500000505#64, 0x0005000500050005#64, 0x0000000011111111#64, 0x0000111100001111#64, 0x0011001100110011#64, 0x0101010101010101#64] : Array (BitVec 64))[q.val]!

def sixOmitsEveryZeroFace (v : BitVec 64) : Bool :=
  ((v &&& 0x00000000000000ff#64 != 0x00000000000000ff#64) &&
    ((v &&& 0x0000000000000f0f#64 != 0x0000000000000f0f#64) &&
    ((v &&& 0x00000000000f000f#64 != 0x00000000000f000f#64) &&
    ((v &&& 0x0000000f0000000f#64 != 0x0000000f0000000f#64) &&
    ((v &&& 0x0000000000003333#64 != 0x0000000000003333#64) &&
    ((v &&& 0x0000000000330033#64 != 0x0000000000330033#64) &&
    ((v &&& 0x0000003300000033#64 != 0x0000003300000033#64) &&
    ((v &&& 0x0000000003030303#64 != 0x0000000003030303#64) &&
    ((v &&& 0x0000030300000303#64 != 0x0000030300000303#64) &&
    ((v &&& 0x0003000300030003#64 != 0x0003000300030003#64) &&
    ((v &&& 0x0000000000005555#64 != 0x0000000000005555#64) &&
    ((v &&& 0x0000000000550055#64 != 0x0000000000550055#64) &&
    ((v &&& 0x0000005500000055#64 != 0x0000005500000055#64) &&
    ((v &&& 0x0000000005050505#64 != 0x0000000005050505#64) &&
    ((v &&& 0x0000050500000505#64 != 0x0000050500000505#64) &&
    ((v &&& 0x0005000500050005#64 != 0x0005000500050005#64) &&
    ((v &&& 0x0000000011111111#64 != 0x0000000011111111#64) &&
    ((v &&& 0x0000111100001111#64 != 0x0000111100001111#64) &&
    ((v &&& 0x0011001100110011#64 != 0x0011001100110011#64) &&
    ((v &&& 0x0101010101010101#64 != 0x0101010101010101#64) &&
    true))))))))))))))))))))

theorem sixOmitsEveryZeroFace_eq (v : BitVec 64) :
    sixOmitsEveryZeroFace v = (List.finRange 20).all
      (fun q => v &&& sixZeroFaceMask q != sixZeroFaceMask q) := rfl

set_option maxHeartbeats 1500000 in
theorem sixCertificate_degreeThree (v : BitVec 64) :
    SixFaceCertificate.hasDegreeThree v = sixAtLeastThree v := by
  unfold SixFaceCertificate.hasDegreeThree sixAtLeastThree sixSwap sixSwapMask
  bv_decide

set_option maxHeartbeats 1500000 in
theorem sixCertificate_degreeFour (v : BitVec 64) :
    SixFaceCertificate.hasDegreeFour v = sixAtLeastFour v := by
  unfold SixFaceCertificate.hasDegreeFour sixAtLeastFour sixSwap sixSwapMask
  bv_decide

set_option maxRecDepth 12000 in
theorem sixCertificate_omitsQuartets (v : BitVec 64) :
    SixFaceCertificate.omitsEveryQuartet v = sixOmitsEveryQuartet v := by
  unfold SixFaceCertificate.omitsEveryQuartet sixOmitsEveryQuartet
  bv_decide

theorem sixCertificate_count (v : BitVec 20) :
    SixFaceCertificate.countTriples v = sixCountTriples v := by
  rw [sixCountTriples_raw]
  simp [SixFaceCertificate.countTriples, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem sixCertificate_signature (v : BitVec 64) :
    SixFaceCertificate.tripleSignature v = sixTripleSignature v := by
  rw [sixTripleSignature_raw]
  simp only [sixTripleBitsRaw,BitVec.ofBoolListLE,BitVec.concat,SixFaceCertificate.tripleSignature]
  bv_decide

theorem sixCertificate_containsZero (v : BitVec 64) (h : v.getLsbD 0 = true) :
    v &&& 1#64 = 1#64 := by bv_decide

set_option maxRecDepth 12000 in
theorem six_degree_three_small_budget_contains_zero_face (v : BitVec 64)
    (hZero : v.getLsbD 0 = true) (hMin : v &&& sixAtLeastThree v = v)
    (hQ : sixOmitsEveryQuartet v = true)
    (hT : sixCountTriples (sixTripleSignature v) ≤ 2#6)
    (hOmit : sixOmitsEveryZeroFace v = true) : False := by
  apply SixFaceCertificate.two_triplet_cover_zero v
  · simpa only [sixCertificate_degreeThree] using hMin
  · simpa only [sixCertificate_omitsQuartets] using hQ
  · exact sixCertificate_containsZero v hZero
  · simpa only [sixCertificate_count,sixCertificate_signature] using hT
  · unfold SixFaceCertificate.coversZero
    unfold sixOmitsEveryZeroFace at hOmit
    bv_decide

end LeanPapers.DirectSums.DS
