import LeanPapers.LowRankCuts

/-!
# Agnostic Learning Through Low-Rank Cuts

This interface re-exports the checked declarations with their original signatures.
For example, use `#check PublicInterface.LowRankCutsMain.boundedReadDNF_serial_manuscript`.
The learners receive membership queries to an arbitrary Boolean labeling of a
uniform cube and produce a standalone predictor.
-/

namespace PublicInterface.LowRankCutsMain

export LeanPapers.LowRankCuts (Cube) -- Definition.
export LeanPapers.LowRankCuts (signedError) -- Definition.
export LeanPapers.LowRankCuts (halfspaceClass) -- Definition.
export LeanPapers.LowRankCuts (boundedReadClass) -- Definition.
export LeanPapers.LowRankCuts (HasLowRankCuts) -- Definition.
export LeanPapers.LowRankCuts (halfspaceCombinationClass) -- Definition.
export LeanPapers.LowRankCuts (dnfManuscriptExponent) -- Definition.

/-! ## Theorem 1.1 — Halfspaces
This is the halfspace question accompanying the COLT 2008 DNF question.
The serial fair-bit learner reaches OPT + ε with probability at least 2/3.
The program bounds charge for training and query-free prediction; the polynomial
claim uses a compact encoding of the requested rational precision.
-/
-- Theorem 1.1. Training and evaluation costs hold for every fair-bit tape.
export LeanPapers.LowRankCuts (binaryHalfspaceFromSerialTape_spec)
-- Theorem 1.1. The 2/3 guarantee for the uniform cube and arbitrary Boolean targets.
export LeanPapers.LowRankCuts (exists_binaryHalfspaceFromFairSerialTape)

/-! ## Theorem 1.2 — Bounded-read DNF
Fix the positive read bound outside at most k unknown exceptional variables.
The serial theorem includes the size of the normalized dyadic precision and
the zero-dimensional cube. General polynomial-size DNF is an open problem.
-/
-- Theorem 1.2. The normalized dyadic precision and its bit length.
export LeanPapers.LowRankCuts (dnfEncodedAccuracy_spec)
-- Theorem 1.2. Resource and accuracy guarantees across all dimensions at fixed positive read bound.
export LeanPapers.LowRankCuts (boundedReadDNF_serial_manuscript)

/-! ## Theorem 2.2 — Low-rank cut framework
Supply a variable order and a uniform rank bound for the cutwise approximations
of a nonempty signed comparator class. The serial bound includes rational
precision, and the accuracy guarantee is measured against the class optimum.
-/
-- Theorem 2.2. The serial learner given an order and a cutwise rank certificate for the class.
export LeanPapers.LowRankCuts (exists_binarySpectralFromFairSerialTape)

/-! ## Remark 3.2 — Fixed-size Boolean combinations
The joint rank bound is uniform in the order. The reciprocal-integer precision
interface gives polynomial training and evaluation costs for a fixed number
of halfspaces.
-/
-- Remark 3.2. Uniform cut ranks for any fixed number of halfspaces.
export LeanPapers.LowRankCuts (halfspaceBooleanCombination_lowRankCuts)
-- Remark 3.2. The reciprocal-precision learner for any fixed number of halfspaces.
export LeanPapers.LowRankCuts (exists_halfspaceCombination_serialLearner_reciprocal)

end PublicInterface.LowRankCutsMain
