import LeanPapers.DirectSums.DSSixBitSoundness

/-! Packed triple-presence bits, with finite degree-two budget checks. -/

namespace LeanPapers.DirectSums.DS

def sixTriplePresent (v : BitVec 64) (q : Fin 20) : Bool :=
  !((List.finRange 8).any (fun p => v &&& sixTriplePatternMask q p == 0#64))

def sixTripleSignature (v : BitVec 64) : BitVec 20 := packBits (sixTriplePresent v)

def sixCountTriplesOn (x : BitVec 20) (indices : List (Fin 20)) : BitVec 6 :=
  indices.foldr (fun i acc => (BitVec.ofBool (x.getLsbD i)).setWidth 6 + acc) 0#6

def sixCountTriples (x : BitVec 20) : BitVec 6 := sixCountTriplesOn x (List.finRange 20)

def sixTripleBitsRaw (v : BitVec 64) : List Bool := [
  !(((v &&& 0x0101010101010101#64 == 0#64) ||
    ((v &&& 0x0202020202020202#64 == 0#64) ||
    ((v &&& 0x0404040404040404#64 == 0#64) ||
    ((v &&& 0x0808080808080808#64 == 0#64) ||
    ((v &&& 0x1010101010101010#64 == 0#64) ||
    ((v &&& 0x2020202020202020#64 == 0#64) ||
    ((v &&& 0x4040404040404040#64 == 0#64) ||
    ((v &&& 0x8080808080808080#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0011001100110011#64 == 0#64) ||
    ((v &&& 0x0022002200220022#64 == 0#64) ||
    ((v &&& 0x0044004400440044#64 == 0#64) ||
    ((v &&& 0x0088008800880088#64 == 0#64) ||
    ((v &&& 0x1100110011001100#64 == 0#64) ||
    ((v &&& 0x2200220022002200#64 == 0#64) ||
    ((v &&& 0x4400440044004400#64 == 0#64) ||
    ((v &&& 0x8800880088008800#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000111100001111#64 == 0#64) ||
    ((v &&& 0x0000222200002222#64 == 0#64) ||
    ((v &&& 0x0000444400004444#64 == 0#64) ||
    ((v &&& 0x0000888800008888#64 == 0#64) ||
    ((v &&& 0x1111000011110000#64 == 0#64) ||
    ((v &&& 0x2222000022220000#64 == 0#64) ||
    ((v &&& 0x4444000044440000#64 == 0#64) ||
    ((v &&& 0x8888000088880000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000011111111#64 == 0#64) ||
    ((v &&& 0x0000000022222222#64 == 0#64) ||
    ((v &&& 0x0000000044444444#64 == 0#64) ||
    ((v &&& 0x0000000088888888#64 == 0#64) ||
    ((v &&& 0x1111111100000000#64 == 0#64) ||
    ((v &&& 0x2222222200000000#64 == 0#64) ||
    ((v &&& 0x4444444400000000#64 == 0#64) ||
    ((v &&& 0x8888888800000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0005000500050005#64 == 0#64) ||
    ((v &&& 0x000a000a000a000a#64 == 0#64) ||
    ((v &&& 0x0050005000500050#64 == 0#64) ||
    ((v &&& 0x00a000a000a000a0#64 == 0#64) ||
    ((v &&& 0x0500050005000500#64 == 0#64) ||
    ((v &&& 0x0a000a000a000a00#64 == 0#64) ||
    ((v &&& 0x5000500050005000#64 == 0#64) ||
    ((v &&& 0xa000a000a000a000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000050500000505#64 == 0#64) ||
    ((v &&& 0x00000a0a00000a0a#64 == 0#64) ||
    ((v &&& 0x0000505000005050#64 == 0#64) ||
    ((v &&& 0x0000a0a00000a0a0#64 == 0#64) ||
    ((v &&& 0x0505000005050000#64 == 0#64) ||
    ((v &&& 0x0a0a00000a0a0000#64 == 0#64) ||
    ((v &&& 0x5050000050500000#64 == 0#64) ||
    ((v &&& 0xa0a00000a0a00000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000005050505#64 == 0#64) ||
    ((v &&& 0x000000000a0a0a0a#64 == 0#64) ||
    ((v &&& 0x0000000050505050#64 == 0#64) ||
    ((v &&& 0x00000000a0a0a0a0#64 == 0#64) ||
    ((v &&& 0x0505050500000000#64 == 0#64) ||
    ((v &&& 0x0a0a0a0a00000000#64 == 0#64) ||
    ((v &&& 0x5050505000000000#64 == 0#64) ||
    ((v &&& 0xa0a0a0a000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000005500000055#64 == 0#64) ||
    ((v &&& 0x000000aa000000aa#64 == 0#64) ||
    ((v &&& 0x0000550000005500#64 == 0#64) ||
    ((v &&& 0x0000aa000000aa00#64 == 0#64) ||
    ((v &&& 0x0055000000550000#64 == 0#64) ||
    ((v &&& 0x00aa000000aa0000#64 == 0#64) ||
    ((v &&& 0x5500000055000000#64 == 0#64) ||
    ((v &&& 0xaa000000aa000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000000550055#64 == 0#64) ||
    ((v &&& 0x0000000000aa00aa#64 == 0#64) ||
    ((v &&& 0x0000000055005500#64 == 0#64) ||
    ((v &&& 0x00000000aa00aa00#64 == 0#64) ||
    ((v &&& 0x0055005500000000#64 == 0#64) ||
    ((v &&& 0x00aa00aa00000000#64 == 0#64) ||
    ((v &&& 0x5500550000000000#64 == 0#64) ||
    ((v &&& 0xaa00aa0000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000000005555#64 == 0#64) ||
    ((v &&& 0x000000000000aaaa#64 == 0#64) ||
    ((v &&& 0x0000000055550000#64 == 0#64) ||
    ((v &&& 0x00000000aaaa0000#64 == 0#64) ||
    ((v &&& 0x0000555500000000#64 == 0#64) ||
    ((v &&& 0x0000aaaa00000000#64 == 0#64) ||
    ((v &&& 0x5555000000000000#64 == 0#64) ||
    ((v &&& 0xaaaa000000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0003000300030003#64 == 0#64) ||
    ((v &&& 0x000c000c000c000c#64 == 0#64) ||
    ((v &&& 0x0030003000300030#64 == 0#64) ||
    ((v &&& 0x00c000c000c000c0#64 == 0#64) ||
    ((v &&& 0x0300030003000300#64 == 0#64) ||
    ((v &&& 0x0c000c000c000c00#64 == 0#64) ||
    ((v &&& 0x3000300030003000#64 == 0#64) ||
    ((v &&& 0xc000c000c000c000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000030300000303#64 == 0#64) ||
    ((v &&& 0x00000c0c00000c0c#64 == 0#64) ||
    ((v &&& 0x0000303000003030#64 == 0#64) ||
    ((v &&& 0x0000c0c00000c0c0#64 == 0#64) ||
    ((v &&& 0x0303000003030000#64 == 0#64) ||
    ((v &&& 0x0c0c00000c0c0000#64 == 0#64) ||
    ((v &&& 0x3030000030300000#64 == 0#64) ||
    ((v &&& 0xc0c00000c0c00000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000003030303#64 == 0#64) ||
    ((v &&& 0x000000000c0c0c0c#64 == 0#64) ||
    ((v &&& 0x0000000030303030#64 == 0#64) ||
    ((v &&& 0x00000000c0c0c0c0#64 == 0#64) ||
    ((v &&& 0x0303030300000000#64 == 0#64) ||
    ((v &&& 0x0c0c0c0c00000000#64 == 0#64) ||
    ((v &&& 0x3030303000000000#64 == 0#64) ||
    ((v &&& 0xc0c0c0c000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000003300000033#64 == 0#64) ||
    ((v &&& 0x000000cc000000cc#64 == 0#64) ||
    ((v &&& 0x0000330000003300#64 == 0#64) ||
    ((v &&& 0x0000cc000000cc00#64 == 0#64) ||
    ((v &&& 0x0033000000330000#64 == 0#64) ||
    ((v &&& 0x00cc000000cc0000#64 == 0#64) ||
    ((v &&& 0x3300000033000000#64 == 0#64) ||
    ((v &&& 0xcc000000cc000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000000330033#64 == 0#64) ||
    ((v &&& 0x0000000000cc00cc#64 == 0#64) ||
    ((v &&& 0x0000000033003300#64 == 0#64) ||
    ((v &&& 0x00000000cc00cc00#64 == 0#64) ||
    ((v &&& 0x0033003300000000#64 == 0#64) ||
    ((v &&& 0x00cc00cc00000000#64 == 0#64) ||
    ((v &&& 0x3300330000000000#64 == 0#64) ||
    ((v &&& 0xcc00cc0000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000000003333#64 == 0#64) ||
    ((v &&& 0x000000000000cccc#64 == 0#64) ||
    ((v &&& 0x0000000033330000#64 == 0#64) ||
    ((v &&& 0x00000000cccc0000#64 == 0#64) ||
    ((v &&& 0x0000333300000000#64 == 0#64) ||
    ((v &&& 0x0000cccc00000000#64 == 0#64) ||
    ((v &&& 0x3333000000000000#64 == 0#64) ||
    ((v &&& 0xcccc000000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000f0000000f#64 == 0#64) ||
    ((v &&& 0x000000f0000000f0#64 == 0#64) ||
    ((v &&& 0x00000f0000000f00#64 == 0#64) ||
    ((v &&& 0x0000f0000000f000#64 == 0#64) ||
    ((v &&& 0x000f0000000f0000#64 == 0#64) ||
    ((v &&& 0x00f0000000f00000#64 == 0#64) ||
    ((v &&& 0x0f0000000f000000#64 == 0#64) ||
    ((v &&& 0xf0000000f0000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x00000000000f000f#64 == 0#64) ||
    ((v &&& 0x0000000000f000f0#64 == 0#64) ||
    ((v &&& 0x000000000f000f00#64 == 0#64) ||
    ((v &&& 0x00000000f000f000#64 == 0#64) ||
    ((v &&& 0x000f000f00000000#64 == 0#64) ||
    ((v &&& 0x00f000f000000000#64 == 0#64) ||
    ((v &&& 0x0f000f0000000000#64 == 0#64) ||
    ((v &&& 0xf000f00000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x0000000000000f0f#64 == 0#64) ||
    ((v &&& 0x000000000000f0f0#64 == 0#64) ||
    ((v &&& 0x000000000f0f0000#64 == 0#64) ||
    ((v &&& 0x00000000f0f00000#64 == 0#64) ||
    ((v &&& 0x00000f0f00000000#64 == 0#64) ||
    ((v &&& 0x0000f0f000000000#64 == 0#64) ||
    ((v &&& 0x0f0f000000000000#64 == 0#64) ||
    ((v &&& 0xf0f0000000000000#64 == 0#64) ||
    false))))))))),
  !(((v &&& 0x00000000000000ff#64 == 0#64) ||
    ((v &&& 0x000000000000ff00#64 == 0#64) ||
    ((v &&& 0x0000000000ff0000#64 == 0#64) ||
    ((v &&& 0x00000000ff000000#64 == 0#64) ||
    ((v &&& 0x000000ff00000000#64 == 0#64) ||
    ((v &&& 0x0000ff0000000000#64 == 0#64) ||
    ((v &&& 0x00ff000000000000#64 == 0#64) ||
    ((v &&& 0xff00000000000000#64 == 0#64) ||
    false)))))))))]

theorem sixTripleSignature_raw (v : BitVec 64) :
    sixTripleSignature v = BitVec.ofBoolListLE (sixTripleBitsRaw v) := rfl

theorem sixCountTriples_raw (x : BitVec 20) :
    sixCountTriples x =
      ((BitVec.ofBool (x.getLsbD 0)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 1)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 2)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 3)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 4)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 5)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 6)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 7)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 8)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 9)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 10)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 11)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 12)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 13)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 14)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 15)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 16)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 17)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 18)).setWidth 6 +
    ((BitVec.ofBool (x.getLsbD 19)).setWidth 6 +
    0#6)))))))))))))))))))) := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem six_small_budget_boundary_owns_triple (v b : BitVec 64)
    (hm : v &&& sixAtLeastThree v = v) (hq : sixOmitsEveryQuartet v = true)
    (hc : v &&& 0x0000000100010117#64 = 0x0000000000000017#64)
    (hT : sixCountTriples (sixTripleSignature v) ≤ 2#6)
    (hb : b = v &&& ~~~sixAtLeastFour v) (hB : sixOmitsEveryTriple b = true) : False := by
  rw [sixCountTriples_raw] at hT
  simp only [sixTripleSignature_raw, sixTripleBitsRaw, BitVec.ofBoolListLE,
    BitVec.concat] at hT
  unfold sixAtLeastThree sixSwap sixSwapMask at hm
  unfold sixAtLeastFour sixSwap sixSwapMask at hb
  unfold sixOmitsEveryQuartet at hq
  unfold sixOmitsEveryTriple at hB
  bv_decide (timeout := 300)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem six_degree_two_budget_three_three (v w : BitVec 64)
    (hc : v &&& 0x0000000100010117#64 = 0x0000000000000017#64)
    (hv : v &&& sixAtLeastThree v = v) (hw : w &&& sixAtLeastThree w = w)
    (hbv : (v &&& ~~~sixAtLeastFour v) &&& w = v &&& ~~~sixAtLeastFour v)
    (hbw : (w &&& ~~~sixAtLeastFour w) &&& v = w &&& ~~~sixAtLeastFour w)
    (hd : sixTripleSignature v &&& sixTripleSignature w = 0#20)
    (hQ : sixOmitsEveryQuartet (v ||| w) = true)
    (hvt : sixCountTriples (sixTripleSignature v) = 3#6)
    (hwt : sixCountTriples (sixTripleSignature w) = 3#6) : False := by
  rw [sixCountTriples_raw] at hvt hwt
  simp only [sixTripleSignature_raw, sixTripleBitsRaw, BitVec.ofBoolListLE,
    BitVec.concat] at hvt hwt hd
  unfold sixAtLeastThree sixSwap sixSwapMask at hv hw
  unfold sixAtLeastFour sixSwap sixSwapMask at hbv hbw
  unfold sixOmitsEveryQuartet at hQ
  bv_decide (timeout := 300)

end LeanPapers.DirectSums.DS
