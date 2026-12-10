# Machine learning theory open problems in Lean 4

**English** · [简体中文](README.zh-CN.md) · [GitHub repository](https://github.com/Lixiaoyiao/learning-theory-lean)

This repository collects AI-assisted mathematical research and Lean 4 formalization experiments. Each manuscript describes its use of generative AI in its disclosure statement. The two flagship preprints have machine-checked core results. The five additional preprints are PDF-only and have not undergone Lean 4 formalization or external peer review.

The seven PDFs are author-attributed preprint builds of the supplied revisions. They use the conference template for typesetting.

**Machine check.** The frozen baseline passed a full build with Lean 4.29.1 and mathlib v4.29.1. The main import closure covered 759 Lean source files and 3,871 Lake build tasks. The audits checked 11,800 main-project theorem declarations and 5,821 declarations from the separate A.4 verification, for **17,621 declarations without `sorryAx`**. These baseline counts precede the public interface files in this release. The main audit records the existing finite-enumeration dependencies and the A.4 audit uses only the three standard Lean axioms. [Main audit](docs/AUDIT_MAIN.txt) · [A.4 audit](docs/AUDIT_A4.txt)

The full release verification completed 4,533 Lake jobs across the main project, the vendored library, A.4, and the two public interfaces. It reproduced both theorem audits and printed the axiom dependencies of 51 public statements.

**Independent statement review.** Lean checks the statements as encoded, including their model and measurability hypotheses. We welcome independent comparisons with the manuscript and the original questions through GitHub Issues and pull requests. Start with the two short public interfaces and use the coverage table to check theorem numbers and scope. [Coverage and model boundaries](docs/COVERAGE.md)

## 1. Lean 4 Verified Preprints (2 Flagship Papers)

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint](papers/01_direct_sums_learning_theory.pdf) · [Lean public interface](PublicInterface/DirectSumsMain.lean) · [Hanneke–Moran–Waknine, COLT 2024 open-problem note](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

The seven entries below cover the unnumbered distribution-free question in §3.1 and Questions 1–6 of the five-page COLT note. Predictions use whole-vector loss for independently chosen factor concepts. The IID distribution-free model permits dependence within each training row.

| COLT 2024 entry | Machine-checked result and scope |
| --- | --- |
| §3.1, distribution-free realizable risk | **Theorem 2.1.** The product risk is comparable to `min(1, r R_H(n))`. The labeled law may make finite samples almost surely realizable without a single global realizing target. The countable discrete model discharges admissibility automatically. The general measurable statement assumes the relevant measurable one-inclusion and single-example identification rules. Finite and infinite DS cases are covered. |
| Q1, fixed input marginal | **Theorem 2.2 and Appendix A.** Checked examples give asymptotic joint savings in the targetwise completed model and in a jointly Borel model. The A.4 independence proof concerns a specified closed first-order ZFC sentence with input and label spaces presented by countable separating generators. The positive model uses the standard Borel marked circle. The targetwise and jointly Borel prediction conventions are stated separately. |
| Q2, uniform convergence | **Theorem 4.1.** Product graph dimension can attain the sharp logarithmic growth `Θ(rd log(2r))`, while other classes attain the sharp lower endpoint. The uniform-deviation bounds use measurable losses and a countable pointwise loss core in the general measure model. |
| Q3, agnostic risk | **Theorems 3.1–3.2 and Corollary 3.3.** Identical one-task curves can give different product rates. The log-free bound is sharp in DS and Natarajan dimension, and the worst-case amplification has order `min(r, √n)`. The general measurable risk bound uses measurable one-inclusion and finite-trace selection. The upper comparison for the amplification uses admissible choices for the relevant class and its power. |
| Q4, PAC list-width product | **Theorem 5.1(a).** PAC list widths multiply exactly for independent nondegenerate factors in the discrete PMF PAC model. The Lean result also covers finite families with heterogeneous factors. |
| Q5, compression widths to PAC list width | **Theorem 5.1(b).** In the discrete PMF model, marginal compression widths `a,b` admit exactly the product PAC widths `ij` with `1 ≤ i ≤ a` and `1 ≤ j ≤ b`. The realizing examples use total classes on countable discrete domains and labels. |
| Q6, four dimension scales | **Theorem 4.1, Proposition 4.2, and Theorems 6.1–6.2 and 7.1–7.2.** Two-factor Graph, Natarajan, Littlestone and ordinary DS dimensions have linear scaling in the marginal dimensions. The anchored Natarajan and Littlestone formulas are exact. A class on five input points has ordinary DS dimension 2 and square dimension 5. The ordinary extrema are `M(1,b)=b+1` for `b ≥ 1` and `M(2,b)=b+3` for `b ≥ 2`. The cross-rank analysis verifies the threshold `q=kℓ` and the high-rank additive regime. Some finite certificates use `native_decide` and bitvector verification, with dependencies recorded in the audit. |

The [companion COLT 2024 paper](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27), Appendix C Question 6, asks about product **compression** width. The general endpoints are sharp. The independent width pair `(2,2)` admitting width `3` remains open. The refined ordinary-DS extremum `M(3,3)` is verified to lie in `{7,8}`, with the exact value open.

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint](papers/02_agnostic_low_rank_cuts.pdf) · [Lean public interface](PublicInterface/LowRankCutsMain.lean) · [Gopalan–Kalai–Klivans, COLT 2008 open-problem note](https://www.cs.utexas.edu/~klivans/q3a.pdf)

| Manuscript entry | Machine-checked result and scope |
| --- | --- |
| Theorem 1.1, halfspace membership queries | An improper learner on the uniform Boolean cube handles arbitrary Boolean target labels. It reaches error `OPT + ε` with probability at least `2/3` in time polynomial jointly in dimension and inverse accuracy, with serial query, random-bit and bit-operation costs. The trained predictor evaluates independently of the target oracle. The verification establishes the asymptotic polynomial claim. The specific exponents displayed in manuscript equation (8) are outside the exact alignment of this release. |
| Remark 3.2, Boolean combinations | A fixed number of halfspaces can be composed by an arbitrary Boolean rule. The cut-rank bound feeds the serial learner and gives a polynomial cost bound at fixed number of halfspaces. |
| Theorem 1.2, bounded-read DNF | The learner handles `s`-term DNF that are read-`r` outside an unknown set of at most `k` coordinates. At fixed read bound, the cost has the stated form `poly_r(n,s,2^k) exp(O_r((1+log(1/ε))²))`. The serial model charges for a normalized dyadic accuracy parameter and covers the zero-dimensional constant case. |
| Theorem 2.2, low-rank-cut framework | With a supplied variable order and the specified cutwise approximation guarantee for the Boolean comparator class, the uniform-cube framework yields statistical, serial training and standalone evaluation guarantees. |

Theorem 1.1 gives a positive answer to the halfspace question in the COLT note. Its main question, joint polynomial-time membership-query agnostic learning of **general polynomial-size DNF**, remains open. Joint polynomial-time **proper** agnostic learning of halfspaces also remains open in the scope discussed by the manuscript.

## 2. Additional AI-Assisted Preprints (PDF Only · Not Yet Formalized in Lean 4)

The summaries report claims made in these five manuscripts. Corrections and independent checks are welcome.

1. **[When Score Values Suffice for Deterministic Diffusion Sampling](papers/03_deterministic_diffusion_sampling.pdf).** Addresses Mirafzali and Marinescu's Problem III.3 on intrinsic-dimension DDIM and probability-flow guarantees without a separate score-Jacobian accuracy assumption. The manuscript gives circle counterexamples to score-value accuracy alone and establishes dimension-uniform guarantees under path and geometric budgets.
2. **[When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit](papers/04_winding_mirror_flow.pdf).** Studies Jacobs and Montúfar's subquadratic-horizon question for implicit bias. The manuscript extends normalized-margin convergence and cluster-point stationarity under the stated radial bound, and constructs a smooth definable example whose cluster directions fill a circle.
3. **[One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW](papers/05_adamw_heavy_tail_separation.pdf).** Addresses Yu and coauthors' question about matching sign-method rates under heavy-tailed stochastic noise. The manuscript gives rate separations for shared scalar controls at batch size one and zero weight decay, including a coordinatewise-independent IID additive-noise construction in a specified momentum regime.
4. **[What ReLU Networks Can Represent and What SGD Can Reach](papers/06_relu_sgd_reachability.pdf).** Addresses Feldman, Kamath and Srebro's COLT 2026 question on whether distribution-free ReLU SGD learning implies low-dimensional linear representation. The manuscript proves an implication in a wide, fixed-depth regime and separates static representation size from the budget required by the specified SGD protocol.
5. **[Reachable Targets, Failed Training in Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf).** Addresses Herty and Liu's question about extending global convergence from a mean-field attention layer to shared-head continuous depth. The manuscript gives realizable counterexamples with failed training and identifies scalar monotonicity and regularization regimes where global convergence holds.

## Quick verification

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html), Git and Python 3.10 or newer. Run the verifier from the checkout root. It uses the pinned Lean toolchain and project dependencies, builds the main project and A.4 verification, checks the frozen interface hashes, and prints the axioms used by the public statements.

```text
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
```

```bash
bash scripts/verify.sh
```

```powershell
pwsh -NoProfile -File ./scripts/verify.ps1
```

The first run can download dependencies and populate Lake's local cache. Pass `--offline` after the dependencies are cached to skip the Mathlib cache download. The verifier reassembles the large LRAT proof input byte-for-byte from four tracked chunks and checks its SHA-256 before building. The reassembled file and fresh audit logs are ignored by Git. New audit logs are written under `.lake/verification/`. Open either public interface in a Lean-enabled editor to inspect the theorem signatures and their stated assumptions.

The finite-certificate build can be memory-intensive. On a machine with limited memory, set `LEAN_NUM_THREADS` to a small positive number before running the verifier.

## Repository navigation

| Location | Contents |
| --- | --- |
| [`papers/`](papers/) | Seven preprint PDFs, ordered as above |
| [`PublicInterface/`](PublicInterface/) | The two short, documented theorem entry points |
| [`LeanPapers/`](LeanPapers/) | Frozen main formalization sources and finite certificates |
| [`verification/`](verification/) | A.4 independence formalization |
| [`docs/COVERAGE.md`](docs/COVERAGE.md) | Verified results, assumptions and partial appendix coverage |
| [`docs/ERRATA.md`](docs/ERRATA.md) | Corrections, counterexamples and statement alignment |
| [`docs/AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt), [`docs/AUDIT_A4.txt`](docs/AUDIT_A4.txt) | Axiom audit records |
| [`scripts/`](scripts/) | Verification commands and frozen file hashes |

## Citation and licensing

Use [CITATION.cff](CITATION.cff) to cite the formalization archive. For a mathematical result, cite the corresponding preprint and theorem number with the version of this repository used for verification.

Original code and Lean proofs use the MIT License. Original documentation and preprints use CC BY 4.0. The pinned Flypitch dependency retains its Apache-2.0 license. [License terms](LICENSES/README.md)
