import LeanPapers.DirectSums
import A4FixedMarginalIidIndependence

/-!
# When Learning Tasks Meet

This interface re-exports the checked declarations with their original signatures.
For example, use `#check PublicInterface.DirectSumsMain.pacListWidth_product`.
Question numbers refer to the COLT 2024 short paper, *Direct Sums in Learning Theory*.
-/

namespace PublicInterface.DirectSumsMain

export LeanPapers.DirectSums.Risk (conceptPower) -- Definition.
export LeanPapers.DirectSums.Risk (sampleRealizableRisk) -- Definition.
export LeanPapers.DirectSums.Risk (measuredUniformDeviation) -- Definition.
export LeanPapers.DirectSums.Risk (measuredAgnosticRisk) -- Definition.
export LeanPapers.DirectSums.Risk (HasCountableLossCore) -- Definition.
export LeanPapers.DirectSums.Risk (AgnosticPACChoices) -- Definition.
export LeanPapers.DirectSums.Lists (pacListWidth) -- Definition.
export LeanPapers.DirectSums.Lists (compressionWidth) -- Definition.
export LeanPapers.DirectSums (HasGraphDim) -- Definition.
export LeanPapers.DirectSums (HasNatarajanDim) -- Definition.
export LeanPapers.DirectSums (HasLittlestoneDim) -- Definition.
export LeanPapers.DirectSums.DS (Exact) -- Definition.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum) -- Definition.
export LeanPapers.DirectSums.DS (ordinaryThreeExtremum) -- Definition.
export A4CH (fixedMarginalIidSeparationSentence) -- Definition.

/-! ## Section 3.1 — Distribution-free realizable direct sum -/
-- Theorem 2.1. IID realizable labeled rows with ordered one-inclusion and identification conditions.
export LeanPapers.DirectSums.Risk (sampleRealizableRisk_power_comparison)
-- Theorem 2.1. The countable discrete model supplies those admissibility conditions.
export LeanPapers.DirectSums.Risk (countableSampleRealizableRisk_power_comparison)
-- Theorem 2.1. Infinite DS gives constant-order risk in the admissible labeled-row model.
export LeanPapers.DirectSums.Risk (sampleRealizableRisk_power_infiniteDS)

/-! ## Q1 — Fixed-marginal separation (Theorem 2.2) -/
-- A.1. Exact deterministic marginal risk in the completed marker model.
export LeanPapers.DirectSums.Risk.CofullMarker (markedDeterministicMinimax_exact)
-- A.1. Exact seeded marginal risk in the completed marker model.
export LeanPapers.DirectSums.Risk.CofullMarker (markedSeededSingleMinimax_exact)
-- A.1. Deterministic product bounds for the same fixed marginal.
export LeanPapers.DirectSums.Risk.CofullMarker (markedDeterministicProductMinimax_bounds)
-- A.1. Seeded product bounds for the same fixed marginal.
export LeanPapers.DirectSums.Risk.CofullMarker (markedSeededProductMinimax_bounds)
-- A.1. The exponential schedule in the targetwise completed iterated model.
export LeanPapers.DirectSums.Risk.CofullMarker (markedRisk_exponential_separation)
-- A.2. Exact targetwise randomized tensorization given a finite-prior minimax identity.
export LeanPapers.DirectSums.Risk.FinitePrior (targetwiseMinimaxRisk_power_of_finite_prior_identity)
-- A.4. The marked-circle schedule under the null-ideal cardinal gap.
export LeanPapers.DirectSums.Risk.StandardCircle (exists_standardCircle_iterated_floor_separation)
-- A.4. The deterministic iterated comparison on standard Borel spaces under CH.
export LeanPapers.DirectSums.Risk (iid_iterated_deterministic_directSum_of_CH)
-- A.5. The two-point fixed marginal in the jointly Borel model.
export LeanPapers.DirectSums.OmegaOne.NamedTags (exists_namedTag_fixedMarginal_counterexample)
-- A.5. The floor-reciprocal repetition schedule for the same fixed marginal.
export LeanPapers.DirectSums.OmegaOne.NamedTags (exists_namedTag_floor_separation)
-- A.4. Independence of the closed first-order ZFC sentence for countably presented Borel data.
export A4MarkedCircle (fixedMarginalIidSeparationSentence_independent)

/-! ## Q2 — Graph dimension and uniform convergence -/
-- Theorem 4.1. The combinatorial logarithmic upper bound for heterogeneous factors.
export LeanPapers.DirectSums (graph_product_log_bound)
-- Theorem 4.1. The pinned graph witness for powers.
export LeanPapers.DirectSums (graph_power_pinned_witness)
-- Theorem 4.1. Full binary classes attain the lower endpoint.
export LeanPapers.DirectSums (graph_full_binary_power)
-- Theorem 4.1. The logarithmic upper order is attained by a fixed binary class.
export LeanPapers.DirectSums (graph_log_lower_uniform)
-- Theorem 4.1. Sharp deviation with measurable losses and a countable pointwise loss core.
export LeanPapers.DirectSums.Risk (measuredUniformDeviation_logFree_two_sided_pointwiseMeasurable)

/-! ## Q3 — Agnostic risk and amplification -/
-- Theorem 3.1. Equal single-task curves and different product rates on countable discrete spaces.
export LeanPapers.DirectSums.Risk (measuredAgnosticRisk_equalCurve_separation)
-- Theorem 3.2. The log-free rate with measurable one-inclusion and menu choices.
export LeanPapers.DirectSums.Risk (measuredAgnosticRisk_logFree_two_sided_of_measurableChoices)
-- Corollary 3.3. Finite witnesses with arbitrary positive DS dimension and Natarajan dimension one.
export LeanPapers.DirectSums.Risk (exists_finite_exactDS_natarajan_one)
-- Corollary 3.3. The sharp supremum with measurable marginal and product choices.
export LeanPapers.DirectSums.Risk (agnosticAmplification_sharp)

/-! ## Q4 and Q5 — PAC list width -/
-- Theorem 5.1(a). Exact two-factor multiplication in discrete PMF PAC for independent nondegenerate factors.
export LeanPapers.DirectSums.Lists (pacListWidth_product)
-- Theorem 5.1(a). Finite-family multiplication also allows heterogeneous partial concepts.
export LeanPapers.DirectSums.Lists (pacListWidth_familyProduct)
-- Theorem 5.1(b). The exact spectrum with countable discrete total-class witnesses.
export LeanPapers.DirectSums.Lists (pacListWidthProduct_spectrum_iff)

/-! ## Q6 — Dimensions and DS refinements -/
-- Theorem 4.1. A nonempty choice from the other factors preserves a graph witness.
export LeanPapers.DirectSums (graph_marginal_witness)
-- Proposition 4.2. The Natarajan formula uses the ordinary and anchored marginal dimensions.
export LeanPapers.DirectSums (natarajan_product_exact)
-- Proposition 4.2. The Littlestone formula uses the ordinary and anchored marginal dimensions.
export LeanPapers.DirectSums (littlestone_product_exact)
-- Theorem 6.1. The five-point six-cycle class has ordinary DS dimension two.
export LeanPapers.DirectSums.DS.SixCycles (marginal_exact)
-- Theorem 6.1. Its square has dimension five, using the finite decisions listed in the audit.
export LeanPapers.DirectSums.DS.SixCycles (square_exact)
-- Theorem 6.2. Ordinary DS bounds for two positive finite marginal dimensions.
export LeanPapers.DirectSums.DS (ordinary_product_bounds)
-- Theorem 6.2. The lower endpoint is attained for each pair of positive marginals.
export LeanPapers.DirectSums.DS (ordinary_product_lower_endpoint_attained)
-- Theorem 6.2. Six-cycle blocks give the lower bound on the extremal product dimension.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum_lower)
-- Theorem 6.2. The extremum for first marginal one and second marginal positive.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum_one)
-- Theorem 6.2. The extremum for first marginal two and second marginal at least two.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum_two)
-- Theorem 6.2. Degenerate endpoint with first marginal zero.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum_zero_left)
-- Theorem 6.2. Degenerate endpoint with second marginal zero.
export LeanPapers.DirectSums.DS (ordinaryProductExtremum_zero_right)

-- Theorem 7.2. Cross-rank outputs below the product threshold are unbounded.
export LeanPapers.DirectSums.DS (unbounded_below_product_threshold)
-- Theorem 7.2. The strict finite upper bound at or above the product threshold.
export LeanPapers.DirectSums.DS (crossRank_product_strict_upper)
-- Theorem 7.2. The additive upper bound in the high-output regime.
export LeanPapers.DirectSums.DS (crossRank_high_upper)
-- Theorem 7.2. Additive attainment in the same high-output regime.
export LeanPapers.DirectSums.DS (crossRank_high_attained)

/-! ## Further endpoint results -/
-- Theorem 5.3. Sharp endpoints for companion Appendix C Q6 with PAC width one.
export LeanPapers.DirectSums.Lists (exists_compression_endpoints_pac_one)
-- Theorems 6.2 and 7.1. The ordinary DS extremum at (3,3) lies in {7,8}.
export LeanPapers.DirectSums.DS (ordinaryThreeExtremum_eq_seven_or_eight)

end PublicInterface.DirectSumsMain
