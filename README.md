<div align="center">

# Machine Learning Theory Open Problems in Lean 4

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

**English** · [简体中文](README.zh-CN.md) · [Public Interfaces](PublicInterface/) · [Coverage & Scope](docs/COVERAGE.md) · [Errata](docs/ERRATA.md)

</div>

---

This repository brings together **seven AI-assisted preprints** tackling open problems across statistical learning theory, computational learning, diffusion sampling, implicit bias, heavy-tailed optimization, and deep learning theory—anchored by **machine-checked Lean 4 formalizations** of the two flagship papers.

Both flagship papers attack official **COLT open-problem notes**: the 2008 Gopalan–Kalai–Klivans question on agnostic learning of halfspaces with membership queries, and the 2024 Hanneke–Moran–Waknine agenda on direct sums in learning theory. Their core results have been formalized end to end in **Lean 4.29.1** (**17,621 audited theorem declarations, 0 `sorryAx`**). Alongside them, we release **five additional PDF-only preprints** targeting sharp open problems from recent 2026 theory papers and COLT 2026—ranging from a smooth definable mirror flow in ℝ³³ that winds forever around a circle to an exponential Pfaffian separation between what ReLU networks can represent and what SGD can reach.

### Highlights at a Glance

- **COLT 2008 Halfspace Open Problem — Solved & Verified in Lean 4** ([Paper 2](papers/02_agnostic_low_rank_cuts.pdf)): Closes the 18-year joint polynomial-time gap on the uniform Boolean cube with a `poly(n, 1/ε)` membership-query agnostic learner (0 test-time queries) powered by a low-rank prefix-cut matrix-chain sweep, plus a sharp `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` learner for bounded-read DNF.
- **COLT 2024 Direct Sums Agenda — 7-for-7 Sweep Verified in Lean 4** ([Paper 1](papers/01_direct_sums_learning_theory.pdf)): Covers all seven questions (§3.1 and Q1–Q6) in Hanneke–Moran–Waknine, including exact PAC list-width multiplication `K(⊗ Hᵢ) = ∏ K(Hᵢ)`, a log-free multiclass agnostic rate beating the logarithmic gap, a **5-point concept class with `DS(F) = 2` yet `DS(F ⊗ F) = 5`** refuting DS additivity (alongside refutations of two prior propositions in the COLT 2024 note), and a standalone **5,821-theorem Flypitch proof of ZFC independence** for fixed-marginal joint savings.
- **Five Additional Open-Problem Preprints (PDF Only)** ([Papers 3–7](#2-five-additional-ai-assisted-preprints-pdf-only)):
  - **Deterministic Diffusion ([Paper 3](papers/03_deterministic_diffusion_sampling.pdf))**: Resolves Mirafzali & Marinescu's Problem III.3—showing score values alone fail on circles (both discrete DDIM and smooth PF-ODE) while an invariant ReLU path budget unlocks ambient-dimension-free clean `W₂` guarantees and exposes a sharp `L = 1` nonexpansivity phase transition.
  - **Winding Mirror Flow ([Paper 4](papers/04_winding_mirror_flow.pdf))**: Answers Jacobs & Montúfar's subquadratic-horizon (`1 < p < 2`) question—proving full KKT stationarity of all cluster directions, yet constructing a smooth definable mirror in ℝ³³ at `p = 4/3` whose normalized iterates never converge and wind forever around an embedded circle.
  - **Heavy-Tail AdamW Separation ([Paper 5](papers/05_adamw_heavy_tail_separation.pdf))**: Answers Yu et al.'s open problem in the negative—proving AdamW suffers an unavoidable polynomial rate gap behind SignSGD/Lion under `1 < p < 2` noise even if both learning rate and stabilizer `ε_t` adapt *after* seeing the current gradient, and realizing it with a single fixed IID noise law for `β₁ ≤ β₂`.
  - **ReLU Representation vs. SGD Reachability ([Paper 6](papers/06_relu_sgd_reachability.pdf))**: Targets Feldman–Kamath–Srebro's COLT 2026 Q1—proving the conjectured `O_d(nB)` linear dimension bound in a wide fixed-depth regime, while establishing an exponential `2^{n/4} / poly(n)` separation between static ReLU capacity and exact-real SGD budget at *any* step size `η > 0` via Pfaffian zero bounds.
  - **Deep Mean-Field Transformer Traps ([Paper 7](papers/07_mean_field_transformers_traps.pdf))**: Answers Herty & Liu's continuous-depth shared-head convergence question in the negative—exhibiting an active-softmax trap from smooth densities with positive initial NTK, a resonant rotational saddle blocking smooth headwise convexification, and a strict nonglobal `W₂` local minimum that survives *every* fixed diffusion level `β ≥ 0`.

> [!NOTE]
> **Machine Verification, AI Disclosure & Open Statement Review**
>
> - **AI Disclosure:** These manuscripts and Lean 4 proofs were produced through AI-assisted mathematical research and formalization workflows. Each PDF carries an explicit AI disclosure statement, and the seven PDFs are author-attributed preprint builds typeset with the conference template.
> - **Audit Summary:** Built and verified on **Lean 4.29.1** + **mathlib v4.29.1** across **4,533 Lake build jobs** (main formalization, vendored libraries, standalone A.4 Flypitch verification, and both public interfaces), auditing **17,621 theorem declarations with 0 `sorryAx`** and 0 undeclared custom axioms, and printing the exact axiom dependencies of **51 public statements**. The A.4 ZFC-independence proof uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); finite-enumeration `native_decide` / bitvector checks for the DS combinatorial certificates are explicitly logged in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) ([AUDIT_A4.txt](docs/AUDIT_A4.txt)).
> - **Formalization Caught Real Edge Cases:** Translating the papers into Lean did more than rubber-stamp proofs—it caught genuine measure-theoretic and quantitative subtleties (such as a countable–cocountable counterexample showing singleton-measurable labels do not automatically make label equality measurable, and exact spectral sign subtleties), all transparently cataloged in [docs/ERRATA.md](docs/ERRATA.md).
> - **Audit the Statements, Not Just the Proofs:** Lean guarantees that every theorem follows from its stated axioms and hypotheses—*not* that an encoded hypothesis silently matches every reader's mental model. We actively welcome skeptical comparisons against the PDFs and original COLT notes via GitHub Issues and PRs. Start with the two short entry points in [`PublicInterface/`](PublicInterface/) and cross-check scope in [docs/COVERAGE.md](docs/COVERAGE.md).

<details>
<summary>Baseline vs. release build breakdown</summary>

- **Frozen baseline build:** 759 reachable Lean source files and 3,871 Lake build tasks in the main import closure, auditing 11,800 main-project theorem declarations plus 5,821 declarations in the separate 624-module A.4 verification (**17,621 declarations total, 0 `sorryAx`**).
- **Full release verification (`scripts/verify.sh` / `verify.ps1`):** 4,533 Lake jobs covering the frozen baseline, vendored libraries, A.4 independence check, and both `PublicInterface/` facades, reproducing both audits and printing axiom dependencies for all 51 exported statements.

</details>

---

## 1. Lean 4 Verified Flagship Preprints

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean Public Interface](PublicInterface/DirectSumsMain.lean) · [Original COLT 2024 Open-Problem Note (Hanneke–Moran–Waknine)](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

Suppose you have to solve `r` independent learning tasks simultaneously and you are graded on getting the **entire vector** right. Does the combined problem scale linearly, multiplicatively, or do surprising synergies and blowups appear? In their five-page COLT 2024 open-problem paper, Hanneke, Moran, and Waknine mapped out seven interlocking questions spanning realizable risk, fixed-marginal savings, uniform convergence, agnostic risk, list-PAC width, compression width, and four combinatorial dimensions.

Paper 1 tackles **all seven entries**—and turns up several genuine surprises along the way. Most strikingly, ordinary Daniely–Shalev-Shwartz (DS) dimension is **not subadditive** under independent products: a tiny class `F` on just **five input points** (108 functions built from three overlapping bipartite 6-cycles) has `DS(F) = 2`, yet its independent square jumps to `DS(F ⊗ F) = 5`! Along the way, the formalization also refutes two unconditional claims from the original COLT 2024 short note (Proposition 2 on Littlestone additivity and Proposition 3(2) on the `DS(F) + DS(G) − 1` lower bound), closes the log-free multiclass agnostic risk curve, and verifies the ZFC independence of fixed-marginal joint savings inside Lean using a pinned Flypitch forcing development.

<p align="center">
  <img src="assets/ds_cycles.png" alt="Three bipartite 6-cycles and positive overlap table realizing DS(F)=2 and DS(F⊗F)=5 on five points" width="90%" />
  <br />
  <sub><em>The 5-point, 108-function superadditivity witness (Theorem 7.1): three overlapping bipartite 6-cycles give <code>DS(F) = 2</code> while every pair of 2-shells interacts to push the independent square to <code>DS(F ⊗ F) = 5</code>—machine-checked in Lean 4.</em></sub>
</p>

| COLT 2024 Entry | Machine-Checked Breakthrough & Exact Verified Scope |
| --- | --- |
| **§3.1** · Distribution-free realizable risk | **Sharp linear-capped scaling `R_{H^r}(n) ≍ min(1, r R_H(n))` (Theorem 2.1).** Covers both finite and infinite DS classes, allowing finite samples to be almost surely realizable without a single global realizing concept.<br><sub>*Verified scope:* Whole-vector loss for independently chosen factor concepts; IID training rows allowing within-row dependence. Countable discrete models discharge admissibility automatically; the general measurable version assumes measurable one-inclusion and single-example identification rules.</sub> |
| **Q1** · Fixed input marginal | **Asymptotic joint savings in ZFC + full ZFC independence (Theorem 2.2 & Appendix A).** Proves strict joint savings both in the targetwise completed model and in a jointly Borel model—and verifies via Flypitch that the fixed-marginal IID separation statement is **independent of ZFC** (true in the random-real model on a standard Borel marked circle; false in a CH collapse model).<br><sub>*Verified scope:* Targetwise and jointly Borel prediction conventions are stated separately. The A.4 independence theorem proves independence of an explicit closed first-order ZFC sentence with input/label spaces given by countable separating generators (5,821 audited theorems; 3 standard Lean axioms only).</sub> |
| **Q2** · Uniform convergence | **Sharp `Θ(rd log(2r))` product Graph-dimension blowup (Theorem 4.1).** Shows `r`-fold products can force an unavoidable `log(2r)` factor in Graph dimension (already attained at `d = 1`), while matching the sharp lower endpoint `max(d, r(d − 1))`.<br><sub>*Verified scope:* Combinatorial bounds hold unconditionally at the finite-trace level; general measure-level uniform-deviation bounds assume measurable losses with a countable pointwise loss core.</sub> |
| **Q3** · Agnostic risk | **Log-free multiclass agnostic minimax rate & sharp `min(r, √n)` amplification (Theorems 3.1–3.2, Corollary 3.3).** Constructs classes with identical single-task deterministic curves whose products diverge (`n^{-1/2}` vs. `min(1, √(r/n))`), proves the sharp log-free rate `min(1, DS(H)/n + √(Ndim(H)/n))`, and pins down worst-case agnostic amplification `sup_H E_{H^r}(n)/E_H(n) ≍ min(r, √n)` using a Brukhim-type Cayley-frame witness built inside Lean.<br><sub>*Verified scope:* General measurable risk bound assumes measurable one-inclusion and finite-trace selection; the upper amplification comparison assumes admissibility for the class and its power.</sub> |
| **Q4** · PAC list-width product | **Exact multiplication `K(⊗ Hᵢ) = ∏ K(Hᵢ)` (Theorem 5.1(a)).** Settles Q4 affirmatively: minimum PAC list widths multiply cleanly with zero synergy for any finite family of independent nondegenerate factors (including heterogeneous factors).<br><sub>*Verified scope:* Proven in the discrete PMF PAC model.</sub> |
| **Q5** · Compression to PAC list width | **Exact product spectrum `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}` (Theorem 5.1(b)).** Completely characterizes every achievable joint PAC list width from marginal compression widths `a, b`.<br><sub>*Verified scope:* Discrete PMF model; realizing constructions use total concept classes on countable discrete domains and label sets.</sub> |
| **Q6** · Four dimension scales | **Linear scaling, exact anchored formulas, `(2, 2) → 5` DS superadditivity & cross-rank threshold `q = kℓ` (Thm. 4.1, Prop. 4.2, Thms. 6.1–6.2, 7.1–7.2).** Proves two-factor linear scaling across Graph, Natarajan, Littlestone, and ordinary DS dimensions; establishes exact anchored Natarajan and binary-tree Littlestone formulas (refuting COLT 2024 Prop. 2); exhibits the 5-point `DS(F) = 2, DS(F ⊗ F) = 5` witness and the 2-point binary counterexample to COLT 2024 Prop. 3(2); proves exact extrema `M(1, b) = b + 1` (`b ≥ 1`) and `M(2, b) = b + 3` (`b ≥ 2`); and verifies the sharp cross-rank phase threshold `q = kℓ` and high-rank exact additivity.<br><sub>*Verified scope:* Finite combinatorial certificates use `native_decide` and bitvector verification, with all dependencies recorded in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt).</sub> |

**Explicitly kept open:** In the [companion COLT 2024 paper](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27) (Appendix C, Question 6), general endpoints for product **compression** width are proved sharp, while whether independent factors of compression width `(2, 2)` can admit joint compression width `3` remains open. For ordinary DS dimension, `M(3, 3)` is narrowed and verified to lie in `{7, 8}`, with the exact value still open.

---

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean Public Interface](PublicInterface/LowRankCutsMain.lean) · [Original COLT 2008 Open-Problem Note (Gopalan–Kalai–Klivans)](https://www.cs.utexas.edu/~klivans/q3a.pdf)

At COLT 2008, Gopalan, Kalai, and Klivans posed the flagship challenge of agnostically learning polynomial-size DNF with membership queries on the uniform Boolean cube `{-1, 1}ⁿ`, and immediately added a sibling question that stayed open for **18 years**: *are halfspaces agnostically learnable with membership queries in time `poly(n, 1/ε)`?* From random examples alone, `L₁` polynomial regression pays `n^{O(ε⁻² log(1/ε))}` (and beating `n^{O(1/ε^{2−β})}` hits learning parity with noise); even with membership queries, the breakthrough proper learner of De, Mossel, Nadimpalli, and Neeman (2026) still paid an additive `2^{O(ε⁻¹⁴ log(1/ε))}` term, leaving joint polynomial time explicitly open.

Paper 2 resolves the COLT 2008 halfspace question by stepping completely outside polynomial regression and heavy-Fourier search. Across any prefix–suffix coordinate cut `(x, y)`, a halfspace's rows are nested by partial linear score, so its `2^j × 2^{n−j}` truth-table unfolding is **approximately low-rank at every cut**. Even though the unfolding has exponential size, querying two independent prefixes `X, X'` paired with one **shared random suffix `Y`** gives an unbiased, unit-second-moment covariance estimator `Ẑ_{ab} = g(X, Y) g(X', Y) φ_a(X) φ_b(X')`. Sweeping left-to-right turns membership queries into a **classical tensor-train / matrix-chain SVD**—yielding a fully polynomial improper learner whose trained predictor evaluates new points with **zero test-time oracle queries**.

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="Shared-suffix covariance estimation, top-K spectral retention, and stored matrix-chain evaluator" width="90%" />
  <br />
  <sub><em>The low-rank-cut weak-learning sweep (Figure 2): (a) two prefixes sharing one random suffix estimate a tiny <code>2K × 2K</code> covariance with unit variance; (b) retaining the top <code>K</code> directions compresses the cut without reading the exponential unfolding; (c) saving the orthogonal transitions yields a standalone predictor requiring zero test-time queries.</em></sub>
</p>

| Manuscript Entry | Machine-Checked Breakthrough & Exact Verified Scope |
| --- | --- |
| **Theorem 1.1** · Agnostic halfspaces with membership queries | **Affirmatively resolves the COLT 2008 halfspace question in `poly(n, 1/ε)` serial time.** Given arbitrary Boolean target labels on the uniform cube `{-1, 1}ⁿ`, the improper learner reaches error `OPT + ε` with probability at least `2/3` in time jointly polynomial in `n` and `1/ε` (counting queries, random bits, and bit operations), outputting a standalone evaluator that makes **zero** queries at test time.<br><sub>*Verified scope:* Machine-checks the asymptotic joint polynomial-time guarantee in the serial model; the concrete numeric exponents displayed in manuscript equation (8) are outside the exact alignment of this release (see [ERRATA.md](docs/ERRATA.md)).</sub> |
| **Remark 3.2** · Boolean combinations of halfspaces | **Extends to arbitrary Boolean functions of any fixed number `b` of halfspaces.** The cut-rank approximation composes cleanly across `b` halfspaces and plugs directly into the serial matrix-chain learner for joint `poly(n, 1/ε)` time at fixed `b`.<br><sub>*Verified scope:* Verified end to end for fixed constant `b`.</sub> |
| **Theorem 1.2** · Bounded-read DNF with unknown hub variables | **Decouples `1/ε` from the exponent on `s` for read-`r` DNF outside `≤ k` unknown coordinates.** Runs in `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` serial time—strictly improving over the `(s/ε)^{O_r(log(1/ε))}` quasipolynomial scaling of standard Fourier routes via complex root-of-unity markers and a tilted `L⁴` tree-summation analysis.<br><sub>*Verified scope:* Charges bit-length for a normalized dyadic accuracy parameter and explicitly covers the zero-dimensional constant edge case.</sub> |
| **Theorem 2.2** · General low-rank-cut learning framework | **Turns low cut-rank geometry into a general agnostic learning primitive.** Given a variable ordering and a comparator class admitting rank-`R` cutwise `L²` approximations across every prefix cut, the framework delivers full statistical, serial training, and standalone evaluation guarantees via Feldman fixed-marginal boosting.<br><sub>*Verified scope:* Verified on the uniform Boolean cube under the stated cutwise approximation budget.</sub> |

**Explicitly kept open:** The main COLT 2008 challenge—joint polynomial-time membership-query agnostic learning of **general polynomial-size DNF**—remains open. Joint polynomial-time **proper** agnostic learning of halfspaces also remains open in the scope discussed by the manuscript.

---

## 2. Five Additional AI-Assisted Preprints (PDF Only)

> [!IMPORTANT]
> **Verification Status:** The five manuscripts below are released as **PDF-only preprints**. They have **not** undergone Lean 4 formalization or external peer review yet. Every highlight below summarizes what the manuscript itself claims; we welcome skeptical reads, independent checks, and counterexamples via Issues.

These five papers apply the same "find the exact structural obstruction, then pin down the sharp threshold" philosophy to five high-profile open problems across modern ML theory—from diffusion samplers and mirror flows to heavy-tailed AdamW, ReLU SGD reachability, and deep mean-field Transformers.

---

### Paper 3 — When Score Values Suffice for Deterministic Diffusion Sampling

[Preprint PDF (25 pp.)](papers/03_deterministic_diffusion_sampling.pdf) · *Target: Mirafzali & Marinescu (2026), Problem III.3*

**The open problem:** Why is DDPM theory so far ahead of DDIM and the probability flow ODE (PF-ODE)? Because DDPM injects fresh noise at every step (allowing Girsanov-style `L²` score guarantees), whereas deterministic samplers query the learned score *along their own off-manifold iterates*. Problem III.3 of Mirafzali & Marinescu's 2026 survey asks whether intrinsic-dimension deterministic sampling guarantees are possible **without** assuming separate accuracy on the score Jacobian.

**What the paper establishes:**
- **Score values alone fail—both discretely and in continuous time:** On a fixed circle, *every* prescribed DDIM grid with `N ≥ 2` steps admits bounded ReLU denoisers with arbitrarily tiny `L²` score error yet clean `W₁` error bounded away from zero via two-query mass compression (**Theorem 2**). Even in continuous time, a smooth potential "moving wall" velocity field achieves `O_q(w^{1/q})` score error in *every* finite `L^q` norm while keeping clean `W₁ > 0.3169` (**Theorem 3**).
- **Ambient-dimension-free clean `W₂` rates via a ReLU path budget:** Introduces an isometrically invariant weight path sum `B(f)` for ReLU denoisers. Combining **Gaussian-orbit BV slope interpolation** with a weighted divergence identity (`−∇² log p_r = I − r² C_z ⪯ I`, requiring no log-concavity) avoids exponential Lipschitz products and yields clean `W₂` error `Õ_K(√(1 + k) (N⁻¹/⁶ + δ¹/¹⁰))` for unit-ball data of covering exponent `k` after `N` uniform DDIM steps (**Theorems 1 & 6**), with an analogous continuous-time PF-ODE bound (**Corollary 7**) and a matched Gaussian-average sampler that removes weight budgets altogether.
- **Exact barriers and a sharp `L = 1` phase transition:** Proves that the `1/3` slope-interpolation exponent is tight, that pure Lipschitz control (`Lip(f_r) ≤ 1 + r`) hits an unavoidable `1/√log(1/δ)` cutoff barrier on circles (**Theorem 8**), and that physical nonexpansivity `r Lip(f_r) ≤ L` undergoes a **sharp phase transition at `L = 1`** (below `1`, the data distribution is forced log-concave and clean error vanishes; above `1`, constant `W₁` failure returns).

---

### Paper 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit

[Preprint PDF (31 pp.)](papers/04_winding_mirror_flow.pdf) · *Target: Jacobs & Montúfar (2026), Section 6*

**The open problem:** Under Euclidean gradient flow on separable data with exponential loss, o-minimal definability (the Lyu–Li / Ji–Telgarsky / Kurdyka–Łojasiewicz picture) guarantees that the normalized parameter vector `θ(t) / ‖θ(t)‖` converges to a *unique* hard-margin KKT direction. Jacobs & Montúfar (2026) extended this picture to smoothened homogeneous mirror potentials of degree `p ≥ 2`, and left open what happens in the **subquadratic horizon regime `1 < p < 2`**.

**What the paper establishes:**
- **Stationarity survives everywhere in `1 < p < 2` (Theorem 2.1):** For any mirror with a genuine `ℓ_p` power horizon and its coenergy radial curvature bound `θᵀ ∇²R(θ) θ ≤ p B`, the normalized margin still converges to a positive limit, and *every* directional cluster point scales to an `ℓ_p` hard-margin Clarke KKT point.
- **Yet directional convergence breaks—even smoothly and definably! (Theorem 1.1):** At `p = 4/3`, the paper constructs a globally smooth (`∇²R ≻ 0`), o-minimal **definable** (nonseparable) mirror `R : ℝ³³ → ℝ` and a single positively 1-homogeneous score `m` whose exponential-loss Clarke mirror flow drives the loss to zero with positive limiting margin—yet its normalized iterates **never stop turning**, accumulating on an entire embedded circle on a double-exponential timescale (`log log t = 3 c^(-κ) + O(1)`). The construction runs through a compact **dual unit-ball reduction** (**Proposition 3.1**), four 8D **spherical 4-design** blocks, an exact SDP moment lift with `c¹⁰⁰ log det` smoothing, and Fenchel conjugacy.
- **A complete positive map:** Directional convergence *is* restored whenever a fixed positive quadratic term keeps the horizon Euclidean, for exact power mirrors, for **every** planar (2D) definable flow (via a moving-ray barrier requiring no KKT isolation), for generic linear tilts, and for strongly convex norm scores—leaving separable definable subquadratic mirrors as the crisp remaining frontier.

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="Projection of the main block spiraling onto an embedded limit circle and clock-scaled distance decay" width="90%" />
  <br />
  <sub><em>A smooth definable mirror flow that refuses to pick a limit direction (Paper 4, Figure 1): (a) the leading orbit at <code>p = 4/3</code> spirals indefinitely around the full embedded circle of KKT directions while auxiliary blocks vanish; (b) clock-scaled <code>ℓ_p</code> distance to the same-angle limit point converges to <code>3^{1/p}</code>.</em></sub>
</p>

---

### Paper 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW

[Preprint PDF (25 pp.)](papers/05_adamw_heavy_tail_separation.pdf) · *Target: Yu, Tao, Wan, Luo, & Zhang (2026), Open Problem*

**The open problem:** In LLM pretraining, stochastic gradients frequently exhibit heavy tails (`1 < p < 2` finite moments). Under coordinatewise `p`-th moment bounds at fixed aggregate curvature and noise, pure sign methods like SignSGD and Lion achieve a dimension-uniform expected average `ℓ₁` gradient norm of `O(T^{-(p-1)/(3p-2)})`. Yu et al. (2026) explicitly asked whether **AdamW** can match that heavy-tailed rate by tuning its learning rate and denominator stabilizer `ε_t`.

**What the paper establishes:**
- **A decisive negative answer—even against a clairvoyant scalar scheduler (Theorem 3.1):** At batch size 1 and zero weight decay, for every `1 < p < 2` and every fixed momentum pair `(β₁, β₂) ∈ [0, 1)²`, AdamW suffers a **strict polynomial rate gap** relative to SignSGD/Lion. On a fixed smooth objective with initial suboptimality `Δ = 2`, `‖L₀‖₁ = 3`, and `‖σ₀‖₁ = 2`, a conditionally unbiased oracle forces `Ω(T⁻ˢ)` for every fixed exponent `s` in an open interval down to `(p − 1)/(2p)` (at `p = 3/2`, every `1/6 < s < 1/5`, compared with SignSGD/Lion's `1/5`)—**even if both scalar controls `(γ_t, E_t)` are chosen adaptively *after* observing the current stochastic gradient `g_t`**.
- **One fixed IID additive noise law already suffices (Corollary 3.2 & Proposition 3.3):** Why does AdamW fail while SignSGD succeeds? Because AdamW forces **one shared scalar offset `E_t`** to protect blocks operating at three incompatible coordinate scales (`D ≫ N ≫ 1`) simultaneously. In the standard ordered-momentum regime `0 ≤ β₁ ≤ β₂ < 1`, this block-replication mechanism doesn't even need a state-dependent oracle—a **single fixed, coordinatewise-independent IID additive noise law** in compact dimension `O(T⁴)` already enforces the full polynomial separation.

---

### Paper 6 — What ReLU Networks Can Represent and What SGD Can Reach

[Preprint PDF (31 pp.)](papers/06_relu_sgd_reachability.pdf) · *Target: Feldman, Kamath, & Srebro (COLT 2026 Invited Open Problem, Question 1)*

**The open problem:** At COLT 2026, Feldman, Kamath, and Srebro asked a foundational question about deep learning's inductive bias: if distribution-free logistic SGD on an `S`-parameter fully connected ReLU network successfully learns a concept class `ℋ` in `T` steps, must `ℋ` have shared linear dimension complexity `dc(ℋ) ≲ ST`?

**What the paper establishes:**
- **Yes in a wide, fixed-depth regime (Theorem 4.1 & Proposition 4.2):** For equal-width ReLU networks of hidden depth `d ≥ 8` on `n` input bits, once width scales as `m ≥ C_d(B⁴ + nB)` (with effective time `B = η m T`), achieving error `< 1/4` across all marginals implies an exact shared linear representation of dimension `O_d(nB) ≤ O'_d(ST)`—and the regime is genuinely nonvacuous, since signed coordinate functions `{±x_i}` are learnable inside it.
- **An exponential gap between static capacity and SGD reachability (Theorem 3.1 & Proposition 3.2):** Constructs an orbit of `2^{⌊3n/4⌋}` Boolean tables that all fit statically inside **one** fixed ReLU architecture of just `S = O(n² 2^{n/2})` weights (and need only `O_ε(n)` samples for an unrestricted static learner). Yet exact-real standard SGD—at **any** positive constant step size `η > 0`—requires `ST = Ω(2^{3n/4} n^{1/4})` to succeed on both the uniform cube and a single point mass: a **`2^{n/4} / poly(n)` exponential separation** between what a network can express and what SGD can reach. The proof balances polynomial sign-pattern counting against **univariate Pfaffian zero bounds** along the step-size continuum `η ∈ (0, ∞)`.
- **Beyond fixed tables:** Also proves a succinct constant-depth `TC⁰` ReLU target that defeats uniform-cube SGD at polynomial horizons (**Proposition 3.4**), a Raz-style finite-state parity rounding threshold for public-query one-pass learners (**Theorem 5.1**), and sparse-code activation and shallow point-mass obstructions (**Section 6**). The general narrow-width form of COLT 2026 Question 1 remains open.

---

### Paper 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers

[Preprint PDF (22 pp.)](papers/07_mean_field_transformers_traps.pdf) · *Target: Herty & Liu (2026), Section 10 & Remark 8.8*

**The open problem:** Herty & Liu (2026) proved global convergence of a regularized mean-field attention layer, but obtained only local guarantees when moving to **deep continuous-depth Transformers that share a single head distribution across depth** (looped / weight-tied attention). Can global convergence be lifted to the deep shared-head regime?

**What the paper establishes:**
- **No—via three distinct geometric and dynamical traps:**
  1. **Active-softmax attraction trap from smooth, positive-NTK initializations (Theorem 3):** On just two unequal-mass scalar tokens, active nonuniform softmax cancels the first-order pooled response while training actively drives down the query coordinate carrying the second-order signal—creating a `W_∞`-open basin of smooth densities with strictly positive initial NTK that collapse to a nonzero-risk trap even though a zero-risk head law exists.
  2. **Resonant rotational saddle blocking convexification (Theorem 5 & Corollary 6):** A full `2π` rotation in 3D creates a bounded trajectory converging to a suboptimal saddle—and mathematically **rules out global convexification by any smooth invertible headwise reparameterization** on a convex domain containing both configurations.
  3. **A strict regularized `W₂` local minimum that survives *all* diffusion (Theorem 7):** Under small weight decay, an exact decoupling between the mean and Ornstein–Uhlenbeck fluctuations produces a strict nonglobal Wasserstein local minimum that refuses to disappear at **every fixed diffusion / temperature level `β ≥ 0`**.
- **Where global convergence returns (Propositions 8 & 10, Theorem 9):** Pinpoints exact regimes where global convergence is restored—monotone two-token scalar readouts and large weight-decay dominating curvature (via displacement convexity / EVI)—unified by quadratic scaling of the accumulated directional kernel.

---

## Quick Verification (Lean 4)

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html), Git, and Python 3.10+. Run the verification script from the repository root—it locks the Lean 4.29.1 toolchain, builds both the main project and the standalone A.4 Flypitch check, verifies the SHA-256 hashes of all frozen files, and prints the axiom dependencies of all 51 public statements.

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
```

**Linux / macOS:**

```bash
bash scripts/verify.sh
```

**Windows (PowerShell):**

```powershell
pwsh -NoProfile -File ./scripts/verify.ps1
```

- **Offline re-runs:** The first run populates Lake's local Mathlib cache; subsequent runs can pass `--offline` to skip network fetches.
- **LRAT certificate reassembly:** To stay within GitHub's per-file limit, the large LRAT proof certificate is stored as four uncompressed Git-tracked chunks and reassembled byte-for-byte with SHA-256 verification before building. Reassembled artifacts and fresh logs (`.lake/verification/`) are gitignored.
- **Low-memory machines:** Finite-certificate builds can be memory-intensive; set `LEAN_NUM_THREADS=2` (or another small positive integer) before running the script if needed.
- **Inspecting statements directly:** Open [`PublicInterface/DirectSumsMain.lean`](PublicInterface/DirectSumsMain.lean) or [`PublicInterface/LowRankCutsMain.lean`](PublicInterface/LowRankCutsMain.lean) in VS Code with the Lean 4 extension to hover over every theorem signature and model hypothesis.

---

## Repository Navigation

| Location | Contents |
| --- | --- |
| [`papers/`](papers/) | All seven preprint PDFs (ordered Papers 1–7) |
| [`PublicInterface/`](PublicInterface/) | Two short, documented Lean 4 theorem facades (51 exported statements) |
| [`LeanPapers/`](LeanPapers/) | Frozen main Lean 4 formalization sources and finite certificates |
| [`verification/`](verification/) | Standalone A.4 ZFC-independence verification (pinned Flypitch) |
| [`docs/COVERAGE.md`](docs/COVERAGE.md) | Theorem-by-theorem coverage, model boundaries, and partial appendix scope |
| [`docs/ERRATA.md`](docs/ERRATA.md) | Mathematical corrections, edge-case counterexamples, and statement alignment |
| [`docs/AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt), [`docs/AUDIT_A4.txt`](docs/AUDIT_A4.txt) | Complete axiom audit logs (17,621 theorems, 0 `sorryAx`) |
| [`scripts/`](scripts/) | End-to-end verification scripts (`verify.sh`, `verify.ps1`) and frozen SHA-256 hashes |
| [`assets/`](assets/) | Figures rendered from the preprints for README presentation |

---

## Citation & Licensing

To cite this formalization archive, use [CITATION.cff](CITATION.cff). To cite a specific mathematical result, please cite the corresponding preprint PDF and theorem number together with the repository version used for verification.

- **Original code & Lean 4 proofs:** [MIT License](LICENSE)
- **Original documentation & preprints:** CC BY 4.0
- **Pinned Flypitch dependency:** Apache-2.0 (see [LICENSES/README.md](LICENSES/README.md))
