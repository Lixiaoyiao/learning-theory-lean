<div align="center">

# Machine Learning Theory Open Problems in Lean 4

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

**English** · [简体中文](README.zh-CN.md) · [Public Interfaces](PublicInterface/) · [Coverage & Scope](docs/COVERAGE.md) · [Errata](docs/ERRATA.md)

</div>

---

This repository gathers **seven AI-assisted preprints** addressing open problems across statistical learning theory, computational learning, generative modeling, optimization, and deep learning theory.

Two flagship papers address official **COLT open-problem notes**—an 18-year-old question on agnostically learning halfspaces from **COLT 2008** and the seven-part direct-sums agenda from **COLT 2024**—with their core theorems formalized and checked end to end in **Lean 4.29.1** (`17,621` audited declarations, `0 sorryAx`). Five additional PDF preprints engage open questions stemming from **NeurIPS 2026**, **COLT 2026**, and recent theory work on deterministic diffusion sampling, heavy-tailed LLM optimization, and mean-field Transformers.

### Overview of the Seven Papers

| # | Paper & Lineage | Core Finding | Status |
| :---: | --- | --- | :---: |
| **1** | **[Direct Sums in Learning Theory](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 Open Problem (Hanneke–Moran–Waknine)</sub> | Addresses all seven questions in the COLT 2024 note—including exact PAC list-width multiplication, a log-free multiclass agnostic rate, a 5-point superadditivity counterexample (`DS(F) = 2`, `DS(F ⊗ F) = 5`) refuting two earlier propositions, and a Flypitch proof of ZFC independence. | **Lean 4 Verified** |
| **2** | **[Agnostic Learning via Low-Rank Cuts](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 Open Problem (Gopalan–Kalai–Klivans)</sub> | Resolves the 18-year uniform-cube halfspace membership-query question in joint `poly(n, 1/ε)` time with zero test-time queries via a matrix-chain SVD sweep, and decouples `1/ε` from the term-count exponent for bounded-read DNF. | **Lean 4 Verified** |
| **3** | **[Deterministic Diffusion Sampling](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / PF-ODE theory · Mirafzali & Marinescu (2026), Prob. III.3</sub> | Shows that small score error alone still allows constant `W₁` failure on a circle for both DDIM and PF-ODE, then recovers ambient-dimension-free `W₂` rates under a ReLU path budget and identifies a sharp phase transition at `L = 1`. | PDF Preprint |
| **4** | **[Winding Mirror Flow](papers/04_winding_mirror_flow.pdf)**<br><sub>Implicit bias · Jacobs & Montúfar (NeurIPS 2026)</sub> | Proves KKT stationarity across subquadratic horizons `1 < p < 2`, yet constructs a smooth, strictly convex, definable mirror in ℝ³³ (`p = 4/3`) whose normalized iterates converge in margin while winding perpetually around an embedded circle. | PDF Preprint |
| **5** | **[Heavy-Tail Rate Separation for AdamW](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>LLM optimization · Yu et al. (2026) Open Problem</sub> | Resolves the heavy-tail AdamW question negatively: even when learning rate and stabilizer `ε_t` adapt after observing the gradient, AdamW incurs a strict polynomial rate gap relative to SignSGD/Lion because one scalar stabilizer cannot regulate incompatible noise scales. | PDF Preprint |
| **6** | **[ReLU Capacity vs. SGD Reachability](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 Invited Open Problem Q1 (Feldman–Kamath–Srebro)</sub> | Proves the conjectured linear dimension bound in wide fixed-depth ReLU networks, while establishing an exponential `2^{n/4} / poly(n)` separation between static network size and exact-real SGD budget at any constant step size `η > 0`. | PDF Preprint |
| **7** | **[Traps in Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf)**<br><sub>Mean-field dynamics · Herty & Liu (2026)</sub> | Shows global convergence does not carry over from one mean-field attention layer to shared-head continuous depth: constructs positive-NTK softmax traps, a rotational saddle blocking smooth headwise convexification, and a strict `W₂` local minimum surviving every diffusion level `β ≥ 0`. | PDF Preprint |

> [!NOTE]
> **AI Disclosure, Machine Audit & Independent Review**
>
> All seven manuscripts and the Lean 4 formalizations were produced with AI-assisted research workflows (documented in each PDF's disclosure statement and typeset as author-attributed preprints).
> - **Audit summary:** Built on **Lean 4.29.1 + mathlib v4.29.1** across **4,533 Lake jobs**, auditing **17,621 theorem declarations with `0 sorryAx`** and printing axiom dependencies for **51 public interface statements** ([AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)). The standalone A.4 independence proof uses only the three standard Lean axioms; finite DS combinatorial certificates use `native_decide` and bitvector checks, all recorded in the main audit.
> - **Subtleties surfaced by Lean:** Formalization uncovered genuine measure-theoretic and spectral edge cases (for instance, singleton-measurable labels do not automatically make label-equality measurable), documented in [docs/ERRATA.md](docs/ERRATA.md).
> - **Statement review:** Lean checks logical validity given the encoded hypotheses. Independent comparisons against the manuscripts and original COLT notes are warmly welcomed via Issues and PRs—start with [`PublicInterface/`](PublicInterface/) and [docs/COVERAGE.md](docs/COVERAGE.md).

<details>
<summary>Baseline vs. full release build breakdown</summary>

- **Frozen baseline:** 759 Lean source files / 3,871 Lake tasks (11,800 main theorems) + separate 624-module A.4 Flypitch verification (5,821 theorems) = **17,621 theorems, `0 sorryAx`**.
- **Full release verification (`scripts/verify.sh` / `verify.ps1`):** 4,533 Lake jobs covering the baseline, vendored libraries, A.4, and both `PublicInterface/` facades (51 exported statements).

</details>

---

## 1. Lean 4 Verified Flagship Preprints

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean Public Interface](PublicInterface/DirectSumsMain.lean) · [COLT 2024 Open-Problem Note](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**Context:** Direct sum questions—whether solving `r` independent copies of a task scales cleanly with `r` or admits unexpected savings or blowups—have a long history in complexity theory and communication complexity. In **COLT 2024**, Hanneke, Moran, and Waknine formulated a seven-part direct-sums agenda for statistical learning theory spanning risk curves, list-PAC learning, sample compression, and combinatorial dimensions.

**Main findings:** We resolve all seven entries in Lean 4. Two results stand out conceptually: first, ordinary Daniely–Shalev-Shwartz (DS) dimension is strictly superadditive—a five-point class of 108 functions built from three overlapping 6-cycles satisfies `DS(F) = 2` while `DS(F ⊗ F) = 5` (alongside refutations of Propositions 2 and 3(2) of the COLT 2024 note); second, whether joint learning saves samples under a fixed input marginal turns out to be **independent of ZFC**, verified in Lean via a pinned Flypitch forcing development (`5,821` theorems, three standard axioms only).

<p align="center">
  <img src="assets/ds_cycles.png" alt="Three bipartite 6-cycles and positive overlap table realizing DS(F)=2 and DS(F⊗F)=5 on five points" width="88%" />
  <br />
  <sub><em>The 5-point, 108-function superadditivity construction (Theorem 7.1): three overlapping 6-cycles hold each factor at <code>DS(F) = 2</code> while lifting the independent square to <code>DS(F ⊗ F) = 5</code>, machine-checked in Lean 4.</em></sub>
</p>

| COLT 2024 Entry | Machine-Checked Result & Verified Scope |
| --- | --- |
| **§3.1** · Realizable risk | **Linear-capped scaling `R_{H^r}(n) ≍ min(1, r R_H(n))` (Thm. 2.1)** for both finite and infinite DS.<br><sub>*Scope:* Whole-vector loss, independent factors, IID rows (within-row dependence permitted), finite-sample a.s. realizability. Countable discrete models discharge admissibility automatically; general measurable models assume measurable one-inclusion and single-example rules.</sub> |
| **Q1** · Fixed marginal | **Joint savings in ZFC and formal ZFC independence (Thm. 2.2, App. A).** Savings are verified in both targetwise and jointly Borel models; fixed-marginal IID separation is independent of ZFC (random-real marked circle vs. CH collapse).<br><sub>*Scope:* Targetwise and jointly Borel conventions stated separately. A.4 proves independence of an explicit closed first-order ZFC sentence via countable separating generators (three standard Lean axioms).</sub> |
| **Q2** · Uniform convergence | **Sharp `Θ(rd log(2r))` product Graph-dimension growth (Thm. 4.1)**—already attained at `d = 1`—and sharp lower endpoint `max(d, r(d − 1))`.<br><sub>*Scope:* Combinatorial bounds hold unconditionally at the finite-trace level; general measure deviation assumes measurable losses with a countable pointwise loss core.</sub> |
| **Q3** · Agnostic risk | **Log-free multiclass minimax bound `min(1, DS(H)/n + √(Ndim(H)/n))` and sharp `min(r, √n)` amplification (Thms. 3.1–3.2, Cor. 3.3).** Identical single-task curves can diverge under products; the worst-case witness is constructed inside Lean via Cayley frames.<br><sub>*Scope:* General measurable rate assumes measurable one-inclusion and finite-trace selection; amplification upper comparison assumes admissibility for the class and its power.</sub> |
| **Q4** · PAC list width | **Exact product formula `K(⊗ Hᵢ) = ∏ K(Hᵢ)` (Thm. 5.1(a))** for any finite family of independent nondegenerate factors.<br><sub>*Scope:* Discrete PMF PAC model.</sub> |
| **Q5** · Compression to PAC | **Exact achievable spectrum `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}` (Thm. 5.1(b))** from marginal compression widths `a, b`.<br><sub>*Scope:* Discrete PMF model; realizing examples use total classes on countable discrete domains and labels.</sub> |
| **Q6** · Four dimensions | **Linear two-factor scaling, `(2, 2) → 5` DS superadditivity, exact `M(1,b)=b+1`, `M(2,b)=b+3`, and cross-rank threshold `q = kℓ` (Thm. 4.1, Prop. 4.2, Thms. 6.1–6.2, 7.1–7.2).** Refutes COLT 2024 Props. 2 and 3(2); proves exact anchored Natarajan and Littlestone formulas and high-rank exact additivity.<br><sub>*Scope:* Finite combinatorial certificates rely on `native_decide` and bitvector verification, logged in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt).</sub> |

*Remaining open boundaries:* In the [companion COLT 2024 paper](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27) (Appendix C, Q6), general endpoints for product **compression** width are proved sharp, while independent `(2, 2) → 3` compression remains open; for ordinary DS dimension, `M(3, 3)` is narrowed to `{7, 8}` with its exact value open.

---

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean Public Interface](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 Open-Problem Note](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**Context:** Agnostically learning halfspaces—finding a linear classifier nearly matching the best possible error under arbitrary label noise—is a foundational benchmark dating back to Kearns, Schapire, and Sellie (1994) and Kalai, Klivans, Mansour, and Servedio (2008). At **COLT 2008**, Gopalan, Kalai, and Klivans asked whether membership queries allow agnostic learning of halfspaces on the uniform Boolean cube in time `poly(n, 1/ε)`. For 18 years, every known algorithm incurred exponential dependence on `1/ε`, from `L₁` polynomial regression (`n^{O(ε⁻² log(1/ε))}`) through De, Mossel, Nadimpalli, and Neeman's 2026 proper learner (`2^{O(ε⁻¹⁴ log(1/ε))}`).

**Main findings:** Rather than relying on polynomial regression or heavy-Fourier search, we exploit the matrix geometry of prefix–suffix cuts: across every coordinate split `(x, y)`, a halfspace's truth table is approximately low-rank. Querying two independent prefixes against one shared random suffix yields an unbiased, unit-variance covariance estimator, turning membership queries into a classical tensor-train / matrix-chain SVD sweep. This resolves the COLT 2008 halfspace question in `poly(n, 1/ε)` time, producing a standalone predictor that requires **zero test-time queries**.

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="Shared-suffix covariance estimation, top-K spectral retention, and stored matrix-chain evaluator" width="88%" />
  <br />
  <sub><em>The low-rank-cut sweep (Figure 2): (a) two prefixes sharing one random suffix estimate a small covariance with unit second moment; (b) retaining top <code>K</code> spectral directions avoids reading the exponential table; (c) storing the orthogonal maps yields a 0-query standalone predictor.</em></sub>
</p>

| Manuscript Entry | Machine-Checked Result & Verified Scope |
| --- | --- |
| **Theorem 1.1** · Agnostic halfspaces | **Resolves the COLT 2008 halfspace question in `poly(n, 1/ε)` serial time.** Achieves error `OPT + ε` (prob. `≥ 2/3`) against arbitrary Boolean labels with zero test-time oracle queries.<br><sub>*Scope:* Verifies the asymptotic joint polynomial-time guarantee in serial query, random-bit, and bit-operation costs; the displayed exponents in equation (8) are outside the exact alignment of this release ([ERRATA.md](docs/ERRATA.md)).</sub> |
| **Remark 3.2** · Combinations | **Extends to arbitrary Boolean combinations of any fixed number `b` of halfspaces** in joint `poly(n, 1/ε)` time.<br><sub>*Scope:* Verified end to end for fixed constant `b`.</sub> |
| **Theorem 1.2** · Bounded-read DNF | **Decouples `1/ε` from the exponent on `s`:** learns `s`-term DNF read-`r` outside `≤ k` unknown variables in `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` via root-of-unity markers and tilted `L⁴` tree summation.<br><sub>*Scope:* Serial model charges normalized dyadic accuracy bit-length and covers the zero-dimensional constant case.</sub> |
| **Theorem 2.2** · General framework | **General uniform-cube agnostic learner for low cut-rank classes**, pairing matrix-chain sweeps with Feldman fixed-marginal boosting.<br><sub>*Scope:* Assumes a known variable order and rank-`R` cutwise `L²` approximation guarantee.</sub> |

*Remaining open boundaries:* The primary COLT 2008 problem—joint polynomial-time agnostic learning of **general polynomial-size DNF**—and **proper** joint polynomial-time agnostic learning of halfspaces remain open.

---

## 2. Five Additional AI-Assisted Preprints (PDF Only)

> [!IMPORTANT]
> **Status:** Papers 3–7 are **PDF-only preprints** and have not undergone Lean 4 formalization or external peer review. Each summary reports claims made in the corresponding manuscript; independent checks and corrections are welcome.

---

### Paper 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF (25 pp.)](papers/03_deterministic_diffusion_sampling.pdf) · *DDIM / PF-ODE theory · Mirafzali & Marinescu (2026), Problem III.3*

- **Why it matters:** Since DDIM (Song et al., ICLR 2021) and Score SDE / Probability Flow ODE (Song et al., ICLR 2021), deterministic samplers have become the workhorse of fast diffusion generation because they eliminate per-step noise injection. Yet convergence theory has long trailed stochastic DDPM: without fresh noise for Girsanov arguments, existing deterministic analyses typically required accurate score Jacobians—an open gap highlighted as Problem III.3 in Mirafzali & Marinescu's 2026 survey on flow and diffusion models.
- **What the paper shows:** Score-value accuracy alone is provably insufficient—on a fixed circle, arbitrarily small score error still permits constant clean `W₁` error on every DDIM grid (`N ≥ 2`, Thm. 2) and for a smooth PF-ODE "moving wall" (`W₁ > 0.3169` despite vanishing `L^q` error for every `q < ∞`, Thm. 3). Adding an invariant ReLU weight path budget `B(f)` restores **ambient-dimension-free** clean `W₂` convergence `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))` for data of covering exponent `k` (Thms. 1 & 6, Cor. 7), while pure Lipschitz control hits a tight `1/√log(1/δ)` barrier (Thm. 8) and physical nonexpansivity `r Lip(f_r) ≤ L` exhibits a sharp phase transition at `L = 1`.
- **Key technique:** Gaussian-orbit BV slope interpolation combined with a non-log-concave weighted divergence identity (`−∇² log p_r ⪯ I`), avoiding exponential Lipschitz products.

---

### Paper 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF (31 pp.)](papers/04_winding_mirror_flow.pdf) · *Implicit bias · Jacobs & Montúfar (NeurIPS 2026)*

- **Why it matters:** A cornerstone of modern deep learning theory—developed by Soudry et al. (2018), Lyu & Li (ICLR 2020), and Ji & Telgarsky (NeurIPS 2020), echoing Thom's gradient conjecture—is that under exponential loss, smooth definable models not only approach max-margin KKT points, they converge to a unique normalized direction. **Jacobs & Montúfar (NeurIPS 2026)** extended this picture to homogeneous mirror flows of degree `p ≥ 2` and left the subquadratic regime `1 < p < 2` open.
- **What the paper shows:** Throughout `1 < p < 2`, normalized margin convergence and KKT stationarity of all cluster directions still hold under the coenergy radial bound (Thm. 2.1). Directional convergence, however, breaks: at `p = 4/3` in **ℝ³³**, a globally smooth (`∇²R ≻ 0`), o-minimal definable (nonseparable) mirror and a single homogeneous score produce a trajectory whose loss vanishes while its normalized direction winds perpetually around an embedded circle on a double-exponential timescale (`log log t = 3 c^(-κ) + O(1)`, Thm. 1.1). Convergence is restored for Euclidean quadratic regularization, exact powers, all planar (2D) definable flows, generic linear tilts, and strongly convex norm scores. *(Separable definable subquadratic mirrors remain open.)*
- **Key technique:** Compact dual unit-ball reduction (Prop. 3.1), four 8D spherical 4-designs, exact SDP moment lifting with `c¹⁰⁰ log det` smoothing, and Fenchel conjugacy.

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="Projection of the main block spiraling onto an embedded limit circle and clock-scaled distance decay" width="88%" />
  <br />
  <sub><em>A smooth definable mirror flow without a directional limit (Paper 4, Figure 1): (a) at <code>p = 4/3</code>, the leading block winds indefinitely around the embedded circle of KKT directions while auxiliary blocks vanish; (b) clock-scaled <code>ℓ_p</code> distance converges to <code>3^{1/p}</code>.</em></sub>
</p>

---

### Paper 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF (25 pp.)](papers/05_adamw_heavy_tail_separation.pdf) · *LLM optimization · Yu, Tao, Wan, Luo, & Zhang (2026) Open Problem*

- **Why it matters:** AdamW (Loshchilov & Hutter, ICLR 2019) is the standard optimizer for pretraining large language models, where empirical studies report heavy-tailed stochastic gradient noise with `1 < p < 2` finite moments (Zhang et al., NeurIPS 2020). Because sign-based methods such as SignSGD and Lion attain a clean dimension-uniform rate `O(T^{-(p-1)/(3p-2)})` under heavy tails, Yu et al. (2026) posed an explicit open problem asking whether AdamW can match that rate by tuning its learning rate and denominator stabilizer `ε_t`.
- **What the paper shows:** The answer is negative at batch size 1 and zero weight decay. For every `1 < p < 2` and every fixed momentum pair `(β₁, β₂) ∈ [0, 1)²`, AdamW suffers a strict polynomial rate gap—remaining `Ω(T⁻ˢ)` for every `s` down to `(p − 1)/(2p)` (at `p = 3/2`, every `1/6 < s < 1/5` versus SignSGD/Lion's `1/5`)—even when both scalar controls `(γ_t, E_t)` are chosen adaptively *after* observing the current gradient (Thm. 3.1). In the standard ordered-momentum regime `0 ≤ β₁ ≤ β₂ < 1`, a single fixed IID additive noise law in `O(T⁴)` dimensions suffices (Cor. 3.2, Prop. 3.3).
- **Key technique:** Three-scale block replication (`D ≫ N ≫ 1`) at fixed aggregate curvature and noise (`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`), forcing one shared scalar stabilizer `E_t` to fail simultaneously across incompatible coordinate scales.

---

### Paper 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF (31 pp.)](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 Invited Open Problem Q1 (Feldman, Kamath, & Srebro)*

- **Why it matters:** What separates deep learning trained by SGD from fixed linear representations? In their **COLT 2026 Invited Open Problem**, Feldman, Kamath, and Srebro noted that all known separations depend on specific input distributions, and asked in Open Question 1 whether distribution-free ReLU SGD learning on `S` parameters for `T` steps always implies linear dimension complexity `dc(ℋ) ≲ ST`.
- **What the paper shows:** In a wide fixed-depth regime (`d ≥ 8`, `m ≥ C_d(B⁴ + nB)` with `B = η m T`), the implication holds—distribution-free SGD yields an exact shared linear representation of dimension `O_d(nB) ≤ O'_d(ST)`—and the regime is nonvacuous, learning signed coordinate functions `{±x_i}` (Thm. 4.1, Prop. 4.2). At the same time, static expressivity and SGD reachability separate exponentially: `2^{⌊3n/4⌋}` Boolean tables fit inside one ReLU architecture of `S = O(n² 2^{n/2})` weights (`O_ε(n)` samples statically), yet exact-real SGD at *any* positive constant step size `η > 0` requires `ST = Ω(2^{3n/4} n^{1/4})`, a `2^{n/4} / poly(n)` gap (Thm. 3.1, Prop. 3.2), alongside a succinct `TC⁰` target (Prop. 3.4) and a finite-state parity rounding threshold (Thm. 5.1). *(General narrow-width Q1 remains open.)*
- **Key technique:** Combining polynomial sign-pattern counting with univariate Pfaffian zero bounds over the step-size continuum `η ∈ (0, ∞)`.

---

### Paper 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF (22 pp.)](papers/07_mean_field_transformers_traps.pdf) · *Mean-field theory · Herty & Liu (2026), Section 10 & Remark 8.8*

- **Why it matters:** Mean-field analysis (Chizat & Bach, NeurIPS 2018; Mei, Montanari, & Nguyen, PNAS 2018) revealed how wide shallow networks converge globally under gradient flow. Herty & Liu (2026) extended global convergence to a single mean-field attention layer, but obtained only local guarantees for deep continuous-depth Transformers sharing one head distribution across depth, leaving global convergence in the deep shared-head regime open.
- **What the paper shows:** Unrestricted global convergence fails via three distinct obstructions: (1) on two unequal-mass scalar tokens, active nonuniform softmax creates a `W_∞`-open basin of smooth densities with strictly positive initial NTK converging to a nonzero-risk trap despite a reachable zero-risk law (Thm. 3); (2) a 3D resonant `2π` rotation yields convergence to a suboptimal saddle and rules out convexification by any smooth invertible headwise reparameterization (Thm. 5, Cor. 6); and (3) small weight decay creates a strict nonglobal `W₂` local minimum that persists at every fixed diffusion level `β ≥ 0` (Thm. 7). Global convergence returns under monotone scalar readout or large weight-decay curvature (Props. 8 & 10, Thm. 9).
- **Key technique:** Quadratic active-softmax cancellation, exact mean / Ornstein–Uhlenbeck free-energy decoupling, and quadratic scaling of the accumulated directional kernel.

---

## Quick Verification (Lean 4)

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html), Git, and Python 3.10+, then run from the repository root:

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

Pass `--offline` after the initial cached run. The script reassembles the four-chunk LRAT certificate byte-for-byte with SHA-256 verification, builds the main project and A.4 check, verifies all frozen hashes, and prints axioms for all 51 public statements. On memory-constrained machines, set `LEAN_NUM_THREADS=2`.

## Repository Navigation

| Location | Contents |
| --- | --- |
| [`papers/`](papers/) | All 7 preprint PDFs (Papers 1–7) |
| [`PublicInterface/`](PublicInterface/) | 2 short Lean 4 entry points (51 exported statements) |
| [`LeanPapers/`](LeanPapers/) | Frozen main Lean 4 sources and finite certificates |
| [`verification/`](verification/) | Standalone A.4 ZFC-independence proof (pinned Flypitch) |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | Verification scripts, frozen SHA-256 hashes, and README figures |

## Citation & Licensing

Cite the formalization archive via [CITATION.cff](CITATION.cff), or cite individual preprints and theorem numbers together with the repository version used for verification. Original code and Lean proofs: [MIT](LICENSE) · Original documentation and preprints: CC BY 4.0 · Pinned Flypitch: Apache-2.0 ([LICENSES/README.md](LICENSES/README.md)).
