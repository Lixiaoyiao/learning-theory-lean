import LeanPapers.DirectSums.DSSixTripleCounts

/-! The finite three-face check for a degree-four tag vertex. -/

namespace LeanPapers.DirectSums.DS

/-- Words lying in exactly one of three packed families. -/
def degreeFourOnceMask (X Y Z : BitVec 64) : BitVec 64 :=
  (X &&& ~~~(Y ||| Z)) ||| (Y &&& ~~~(X ||| Z)) ||| (Z &&& ~~~(X ||| Y))

/-- The owned triples are the free axes of the three faces. A face is
encoded by its complementary fixed axes. -/
def degreeFourOwned (a b c i : Fin 20) : Bool :=
  decide (sixTripleSet i = (sixTripleSet a)ᶜ ∨ sixTripleSet i = (sixTripleSet b)ᶜ ∨
    sixTripleSet i = (sixTripleSet c)ᶜ)

/-- For three faces with distinct free triples, if their exactly-once
rows shatter no owned triple, their union shatters only owned triples.
The first face is fixed to the zero pattern on axes 3, 4 and 5. -/
theorem degreeFour_normalized_three_face_certificate : ∀ (b c : Fin 20) (p q : Fin 8),
    b ≠ 19 → c ≠ 19 → b ≠ c →
    let A := sixTriplePatternMask 19 0
    let B := sixTriplePatternMask b p
    let C := sixTriplePatternMask c q
    (∀ i : Fin 20, degreeFourOwned 19 b c i = true →
      sixTriplePresent (degreeFourOnceMask A B C) i = false) →
    ∀ i : Fin 20, sixTriplePresent (A ||| B ||| C) i = true →
      degreeFourOwned 19 b c i = true := by
  native_decide

end LeanPapers.DirectSums.DS
