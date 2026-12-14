<div align="center">

# Machine Learning Theory Open Problems in Lean 4

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-9_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

**English** · [简体中文](README.zh-CN.md) · [Public Interfaces](PublicInterface/) · [Coverage & Scope](docs/COVERAGE.md) · [Errata](docs/ERRATA.md)

</div>

---

**Nine AI-assisted preprints on open problems in machine learning theory—anchored by two official COLT open-problem solutions verified end to end in Lean 4 (`17,621` audited theorems, `0 sorryAx`).**

The two flagship papers tackle official **COLT open-problem notes**—the **18-year-old** halfspace learning question from **COLT 2008** and the **seven-part** direct-sums agenda from **COLT 2024**—with their core proofs machine-checked in Lean 4.29.1. Seven additional PDF preprints address open problems arising from **COLT 2003** (Blum's uniform-distribution junta problem), **COLT 2022** (proper decision-tree learning), **COLT 2026**, **NeurIPS 2026**, deterministic diffusion sampling, heavy-tailed LLM optimization, and deep mean-field Transformers.

### At a Glance

| # | Paper & Lineage | The Bottom Line | Status |
| :---: | --- | --- | :---: |
| **1** | **[Direct Sums in Learning Theory](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 Open Problem (Hanneke–Moran–Waknine)</sub> | **All seven questions resolved, DS subadditivity refuted on 5 points, and ZFC independence verified in Lean.** A 5-point class jumps from `DS(F) = 2` to `DS(F ⊗ F) = 5` (refuting two prior claims in the COLT note), and fixed-marginal joint savings are proved independent of ZFC via Flypitch. | **Lean 4 Verified** |
| **2** | **[Agnostic Learning via Low-Rank Cuts](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 Open Problem (Gopalan–Kalai–Klivans)</sub> | **An 18-year exponential barrier falls: agnostic halfspaces in `poly(n, 1/ε)` with zero test-time queries.** Replaces polynomial regression and Fourier search with a low-rank prefix-cut matrix-chain sweep, and decouples `1/ε` from the term-count exponent for bounded-read DNF. | **Lean 4 Verified** |
| **3** | **[Deterministic Diffusion Sampling](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / PF-ODE · Mirafzali & Marinescu (2026), Prob. III.3</sub> | **Ambient-dimension-free `W₂` rates without score Jacobians—via a single ReLU path budget.** Shows score-value error alone fails on a circle for both DDIM and PF-ODE, then recovers clean dimension-free rates and a sharp phase transition at `L = 1`. | PDF Preprint |
| **4** | **[Winding Mirror Flow](papers/04_winding_mirror_flow.pdf)**<br><sub>Implicit bias · Jacobs & Montúfar (NeurIPS 2026)</sub> | **Loss vanishes and margin converges, yet the weight direction orbits a circle forever.** Proves KKT stationarity throughout `1 < p < 2`, then builds a smooth, strictly convex, definable mirror in ℝ³³ (`p = 4/3`) that breaks the classical definable convergence picture. | PDF Preprint |
| **5** | **[Heavy-Tail Rate Separation for AdamW](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>LLM optimization · Yu et al. (2026) Open Problem</sub> | **Under heavy tails, AdamW structurally trails SignSGD and Lion—doubling the Kim–Fan exponent gap with pure IID noise.** One shared stabilizer `ε_t` fails across mismatched scales, lowering the ordered-momentum floor from `(p − 1)/(2p)` to `2(p − 1)²/[p(3p − 2)]` even under hindsight scalar tuning. | PDF Preprint |
| **6** | **[ReLU Capacity vs. SGD Reachability](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 Invited Open Problem Q1 (Feldman–Kamath–Srebro)</sub> | **A `2^{n/4} / poly(n)` exponential cliff separates what a ReLU net can store from what SGD can reach.** Proves the conjectured linear dimension bound in wide fixed-depth nets, while showing exact-real SGD needs exponential budget at *any* constant step size `η > 0`. | PDF Preprint |
| **7** | **[Traps in Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf)**<br><sub>Mean-field dynamics · Herty & Liu (2026)</sub> | **Weight-shared deep Transformers admit local traps that even fixed diffusion cannot erase.** Exhibits positive-NTK active-softmax traps, a resonant rotation ruling out smooth headwise convexification, and a strict `W₂` local minimum persisting at every `β ≥ 0`. | PDF Preprint |
| **8** | **[The Price of Independence in Learning Juntas](papers/08_price_of_independence_juntas.pdf)**<br><sub>COLT 2003 (Blum) · FOCS 2003 (Bshouty et al.) · Vardi (2026)</sub> | **Uniform-distribution LWE hardness for `log n`-juntas—separating independent examples from random walks.** Compresses nine noisy LWE equations into one clean uniform example via power-of-two affine transport, plus tight sample–time and `Θ((log n)²)` MQ tradeoffs under sparse parity. | PDF Preprint |
| **9** | **[The Cost of Returning a Decision Tree](papers/09_cost_of_returning_decision_tree.pdf)**<br><sub>COLT 2022 Open Problem (Blanc–Lange–Qiao–Tan)</sub> | **Returning an explicit tree is conditionally hard even with uniform membership queries.** A poly-time proper learner would solve `k × k` Grid Clique in `2^{O(k)}` and arbitrary-width SAT in subexponential time; also gives a sharp `n = O(D)` boundary, a `2^{O(D^{3/2})}` learner, and tight greedy/certificate barriers. | PDF Preprint |

> [!NOTE]
> **AI Disclosure, Machine Audit & Statement Review**
>
> All nine manuscripts and the two Lean 4 formalizations were produced via AI-assisted research workflows (disclosed inside each PDF; typeset as author-attributed preprints).
> - **Verified build:** **Lean 4.29.1 + mathlib v4.29.1** · **4,533 Lake jobs** · **17,621 audited declarations, `0 sorryAx`** · **51 public statements** with printed axiom dependencies ([AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)). The standalone A.4 independence proof uses only the three standard Lean axioms; finite DS certificates use `native_decide` and bitvector checks, all logged openly.
> - **Real edge cases caught by Lean:** Formalization exposed genuine measure-theoretic and spectral subtleties (such as a countable–cocountable counterexample where singleton-measurable labels do not make label equality measurable), documented in [docs/ERRATA.md](docs/ERRATA.md).
> - **Audit the statements:** Lean verifies deductions from the encoded hypotheses. Independent checks comparing our signatures against the manuscripts and original COLT notes are welcome via Issues and PRs—start with [`PublicInterface/`](PublicInterface/) and [docs/COVERAGE.md](docs/COVERAGE.md).

<details>
<summary>Baseline vs. full release build breakdown</summary>

- **Frozen baseline:** 759 Lean source files / 3,871 Lake tasks (11,800 main theorems) + separate 624-module A.4 Flypitch check (5,821 theorems) = **17,621 theorems, `0 sorryAx`**.
- **Full release verification (`scripts/verify.sh` / `verify.ps1`):** 4,533 Lake jobs covering the baseline, vendored libraries, A.4, and both `PublicInterface/` facades (51 exported statements).

</details>

---

## 1. Lean 4 Verified Flagships (2 Papers)

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean Public Interface](PublicInterface/DirectSumsMain.lean) · [COLT 2024 Open-Problem Note](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**All seven questions of the COLT 2024 Direct Sums agenda resolved in Lean 4—including a 5-point `DS(F) = 2 → DS(F ⊗ F) = 5` superadditivity counterexample and a Flypitch proof of ZFC independence.**

Direct-sum questions—whether solving `r` independent copies of a task scales cleanly with `r` or invites hidden savings and blowups—have shaped complexity theory for decades. At **COLT 2024**, Hanneke, Moran, and Waknine laid out a seven-part direct-sums agenda for statistical learning theory. Our Lean-verified resolution reveals two sharp turns: ordinary DS dimension is strictly superadditive on just **5 input points** (three interlocking 6-cycles, 108 functions, refuting Propositions 2 and 3(2) of the COLT 2024 note along the way), and fixed-marginal joint sample savings turn out to be **independent of ZFC**, verified inside Lean (`5,821` theorems, three standard axioms only).

<p align="center">
  <img src="assets/ds_cycles.png" alt="Three bipartite 6-cycles and positive overlap table realizing DS(F)=2 and DS(F⊗F)=5 on five points" width="88%" />
  <br />
  <sub><em>The 5-point, 108-function superadditivity construction (Theorem 7.1): three overlapping 6-cycles hold each factor at <code>DS(F) = 2</code> while lifting the independent square to <code>DS(F ⊗ F) = 5</code>, machine-checked in Lean 4.</em></sub>
</p>

| COLT 2024 Entry | Machine-Checked Result & Verified Scope |
| --- | --- |
| **§3.1** · Realizable risk | **Exact linear-capped scaling `R_{H^r}(n) ≍ min(1, r R_H(n))` (Thm. 2.1)** for finite and infinite DS.<br><sub>*Scope:* Whole-vector loss, independent factors, IID rows (within-row dependence allowed), finite-sample a.s. realizability. Discrete models auto-discharge admissibility; general measurable assumes measurable one-inclusion and single-example rules.</sub> |
| **Q1** · Fixed marginal | **Joint savings in ZFC + formal ZFC independence (Thm. 2.2, App. A).** Savings hold in targetwise and jointly Borel models; fixed-marginal IID separation is independent of ZFC (random-real marked circle vs. CH collapse).<br><sub>*Scope:* Both prediction conventions stated separately. A.4 proves independence of an explicit closed first-order ZFC sentence via countable separating generators (three standard Lean axioms).</sub> |
| **Q2** · Uniform convergence | **Sharp `Θ(rd log(2r))` product Graph-dimension growth (Thm. 4.1)**—already attained at `d = 1`—and sharp lower endpoint `max(d, r(d − 1))`.<br><sub>*Scope:* Finite-trace bounds unconditional; general measure deviation assumes measurable losses with a countable pointwise loss core.</sub> |
| **Q3** · Agnostic risk | **Log-free multiclass minimax bound `min(1, DS(H)/n + √(Ndim(H)/n))` and sharp `min(r, √n)` amplification (Thms. 3.1–3.2, Cor. 3.3).** Identical single-task curves can diverge under products; the worst-case Cayley-frame witness is constructed in Lean.<br><sub>*Scope:* General measurable rate assumes measurable one-inclusion and finite-trace selection; amplification upper comparison assumes admissibility for the class and its power.</sub> |
| **Q4** · PAC list width | **Exact product law `K(⊗ Hᵢ) = ∏ K(Hᵢ)` (Thm. 5.1(a))** for any finite family of independent nondegenerate factors.<br><sub>*Scope:* Discrete PMF PAC model.</sub> |
| **Q5** · Compression → PAC | **Exact achievable spectrum `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}` (Thm. 5.1(b))** from marginal compression widths `a, b`.<br><sub>*Scope:* Discrete PMF model; realizing examples use total classes on countable discrete domains and labels.</sub> |
| **Q6** · Four dimensions | **Linear two-factor scaling, `(2, 2) → 5` DS superadditivity, exact `M(1,b)=b+1`, `M(2,b)=b+3`, and cross-rank threshold `q = kℓ` (Thm. 4.1, Prop. 4.2, Thms. 6.1–6.2, 7.1–7.2).** Refutes COLT 2024 Props. 2 and 3(2); proves exact anchored Natarajan/Littlestone formulas and high-rank exact additivity.<br><sub>*Scope:* Finite combinatorial certificates use `native_decide` and bitvector checks, logged in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt).</sub> |

*Open boundaries:* Companion COLT 2024 Appendix C Q6 independent **compression** width `(2, 2) → 3` (endpoints proved sharp), and exact `M(3, 3) ∈ {7, 8}`.

---

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean Public Interface](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 Open-Problem Note](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**Closes an 18-year COLT 2008 open problem: agnostic halfspaces on the uniform Boolean cube in `poly(n, 1/ε)` time, with zero queries at test time.**

Agnostic learning of halfspaces—matching the best linear classifier under arbitrary label noise—dates back to Kearns–Schapire–Sellie (1994) and Kalai–Klivans–Mansour–Servedio (2008). At **COLT 2008**, Gopalan, Kalai, and Klivans asked whether membership queries allow `poly(n, 1/ε)` agnostic learning on the uniform cube. For 18 years, every route—from `L₁` regression (`n^{O(ε⁻² log(1/ε))}`) to De et al. (2026)'s proper learner (`2^{O(ε⁻¹⁴ log(1/ε))}`)—paid an exponential cost in `1/ε`. By viewing prefix–suffix truth-table slices as **approximately low-rank matrices** and pairing two random prefixes with one shared suffix, membership queries become a classical matrix-chain SVD sweep—resolving the halfspace question in joint polynomial time and outputting a standalone 0-query predictor.

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="Shared-suffix covariance estimation, top-K spectral retention, and stored matrix-chain evaluator" width="88%" />
  <br />
  <sub><em>The low-rank-cut sweep (Figure 2): (a) two prefixes sharing one suffix estimate a small covariance with unit variance; (b) retaining top <code>K</code> spectral directions avoids reading the exponential table; (c) storing the orthogonal maps yields a 0-query standalone predictor.</em></sub>
</p>

| Manuscript Entry | Machine-Checked Result & Verified Scope |
| --- | --- |
| **Theorem 1.1** · Agnostic halfspaces | **Resolves the COLT 2008 halfspace question in `poly(n, 1/ε)` serial time.** Reaches `OPT + ε` (prob. `≥ 2/3`) for arbitrary Boolean labels with **zero test-time queries**.<br><sub>*Scope:* Verifies the asymptotic joint polynomial-time guarantee in serial query, random-bit, and bit-operation costs; equation (8)'s concrete numeric exponents are outside this release's alignment ([ERRATA.md](docs/ERRATA.md)).</sub> |
| **Remark 3.2** · Combinations | **Extends to arbitrary Boolean combinations of any fixed number `b` of halfspaces** in joint `poly(n, 1/ε)` time.<br><sub>*Scope:* Verified end to end for fixed constant `b`.</sub> |
| **Theorem 1.2** · Bounded-read DNF | **Decouples `1/ε` from the exponent on `s`:** learns `s`-term DNF read-`r` outside `≤ k` unknown hubs in `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` via root-of-unity markers and tilted `L⁴` tree summation.<br><sub>*Scope:* Charges normalized dyadic accuracy bit-length and covers the zero-dimensional constant case.</sub> |
| **Theorem 2.2** · General framework | **A general uniform-cube agnostic learner for low cut-rank classes**, combining matrix-chain sweeps with Feldman fixed-marginal boosting.<br><sub>*Scope:* Assumes a known variable order and rank-`R` cutwise `L²` approximation guarantee.</sub> |

*Open boundaries:* The main COLT 2008 challenge (**general polynomial-size DNF**) and **proper** joint polynomial-time agnostic halfspaces remain open.

---

## 2. Seven Additional AI-Assisted Preprints (PDF Only)

> [!IMPORTANT]
> **Verification status:** Papers 3–9 are **PDF-only preprints** and have not yet undergone Lean 4 formalization or external peer review. Summaries below reflect each manuscript's claims; independent checks and corrections are welcome.

---

### Paper 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF (25 pp.)](papers/03_deterministic_diffusion_sampling.pdf) · *DDIM / PF-ODE theory · Mirafzali & Marinescu (2026), Problem III.3*

**Score error alone cannot keep deterministic diffusion samplers on manifold; one ReLU path budget replaces score Jacobians and yields ambient-dimension-free convergence.**

- **Lineage:** Since DDIM and the probability flow ODE (Song et al., ICLR 2021) became standard for fast diffusion generation, theory has lagged behind stochastic DDPM: without per-step noise for Girsanov bounds, deterministic guarantees routinely assumed accurate score Jacobians (Mirafzali & Marinescu 2026, Problem III.3).
- **Results:** On a fixed circle, arbitrarily tiny score error still permits constant clean `W₁` failure on every DDIM grid (`N ≥ 2`, Thm. 2) and for a smooth PF-ODE "moving wall" (`L^q` score error vanishing for every `q < ∞`, clean `W₁ > 0.3169`, Thm. 3). Under an invariant ReLU path budget `B(f)`, unit-ball data of covering exponent `k` attain **ambient-dimension-free** clean `W₂` error `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))` (Thms. 1 & 6, Cor. 7; a matched Gaussian-average sampler removes weight budgets altogether). Pure Lipschitz control hits a tight `1/√log(1/δ)` barrier (Thm. 8), and physical nonexpansivity `r Lip(f_r) ≤ L` shows a sharp phase transition at **`L = 1`**.
- **Core machinery:** Gaussian-orbit BV slope interpolation + a non-log-concave weighted divergence identity (`−∇² log p_r ⪯ I`), avoiding exponential Lipschitz products.

---

### Paper 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF (31 pp.)](papers/04_winding_mirror_flow.pdf) · *Implicit bias · Jacobs & Montúfar (NeurIPS 2026)*

**In subquadratic mirror flows, loss can vanish and margin can converge while the weight direction winds around a circle forever.**

- **Lineage:** Why overparameterized models select max-margin solutions is a pillar of deep learning theory: Soudry et al. (2018), Lyu & Li (ICLR 2020), and Ji & Telgarsky (NeurIPS 2020) showed that under exponential loss, smooth definable models converge to a unique direction (echoing Thom's gradient conjecture). **Jacobs & Montúfar (NeurIPS 2026)** extended this to mirror degrees `p ≥ 2` and left `1 < p < 2` open.
- **Results:** Across all of `1 < p < 2`, normalized margin convergence and KKT stationarity of every cluster direction survive (Thm. 2.1). Directional convergence breaks: at `p = 4/3` in **ℝ³³**, a globally smooth (`∇²R ≻ 0`), o-minimal definable (nonseparable) mirror produces a flow winding indefinitely around an embedded circle on a double-exponential clock (`log log t = 3 c^(-κ) + O(1)`, Thm. 1.1). Convergence returns under quadratic regularization, exact powers, all 2D definable flows, generic linear tilts, and strongly convex norm scores. *(Separable definable subquadratic mirrors remain open.)*
- **Core machinery:** Compact dual unit-ball reduction (Prop. 3.1) + four 8D spherical 4-designs + exact SDP moment lift (`c¹⁰⁰ log det` barrier) + Fenchel conjugacy.

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="Projection of the main block spiraling onto an embedded limit circle and clock-scaled distance decay" width="88%" />
  <br />
  <sub><em>A smooth definable mirror flow without a directional limit (Paper 4, Figure 1): (a) at <code>p = 4/3</code>, the leading orbit winds indefinitely around the KKT circle while auxiliary blocks vanish; (b) clock-scaled <code>ℓ_p</code> distance settles onto <code>3^{1/p}</code>.</em></sub>
</p>

---

### Paper 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF (26 pp.)](papers/05_adamw_heavy_tail_separation.pdf) · *LLM optimization · Yu, Tao, Wan, Luo, & Zhang (2026) Open Problem*

**Under heavy-tailed noise, AdamW structurally trails SignSGD and Lion—strictly tightening Kim & Fan (2026)'s barrier and doubling the limiting exponent gap across all `1 < p < 2` using coordinatewise-independent IID noise.**

- **Lineage:** **AdamW** (Loshchilov & Hutter, ICLR 2019) is the default LLM optimizer, yet empirical studies report heavy-tailed gradient noise with `1 < p < 2` finite moments (Zhang et al., NeurIPS 2020). Because SignSGD and Lion attain dimension-uniform `O(T^{-(p-1)/(3p-2)})` rates under heavy tails, Yu et al. (2026) asked whether tuned AdamW can match them; Kim & Fan (2026) established an `Ω(T^{-(p-1)/(2p)})` shared-stabilizer barrier using paired coordinates with a shared sign.
- **Results:** At batch size 1 and zero weight decay, the separation widens sharply even when `(γ_t, E_t)` adapt *after* seeing `g_t`. Across the standard ordered regime `0 ≤ β₁ ≤ β₂ < 1`, a single fixed objective and **coordinatewise-independent IID** additive noise law in `O(T⁴)` dimensions pushes the lower-bound exponent infimum down to **`s_IID(p) = 2(p − 1)² / [p(3p − 2)]`** (Thm. 3.1)—doubling the limiting gap to SignSGD/Lion everywhere (at `p = 3/2`, tightening the floor from `T⁻¹/⁶` to `T⁻²/¹⁵` against SignSGD's `T⁻¹/⁵`, gap `1/15`, and vanishing quadratically as `2(p − 1)²` as `p ↓ 1`). A guarded conditional oracle extends the `(p − 1)/(2p)` barrier to all fixed `(β₁, β₂) ∈ [0, 1)²` in `O(T⁷)` dimensions (Thm. 3.2), and both extend to infinite conditional variance (Cor. H.1).
- **Core machinery:** Decoupled three-scale block replication (`D ≫ N ≫ 1`, `u₁ = 1 + δ`) at fixed aggregate budget (`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`), trapping one shared scalar stabilizer `E_t` across incompatible coordinate scales.

---

### Paper 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF (31 pp.)](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 Invited Open Problem Q1 (Feldman, Kamath, & Srebro)*

**Wide ReLU SGD indeed implies low linear dimension; yet static network capacity and SGD reachability are separated by a `2^{n/4} / poly(n)` exponential cliff.**

- **Lineage:** What separates SGD-trained neural networks from linear models? In their **COLT 2026 Invited Open Problem**, Feldman, Kamath, and Srebro noted that all known separations depend on specific input distributions, asking in Q1 whether distribution-free ReLU SGD implies `dc(ℋ) ≲ ST`.
- **Results:** At fixed depth `d ≥ 8` and width `m ≥ C_d(B⁴ + nB)` (`B = η m T`), the conjecture holds—distribution-free SGD yields exact shared linear dimension `O_d(nB) ≤ O'_d(ST)` (nonvacuous: `{±x_i}` is learnable, Thm. 4.1, Prop. 4.2). Meanwhile, `2^{⌊3n/4⌋}` Boolean tables fit statically in one ReLU net of `S = O(n² 2^{n/2})` weights (`O_ε(n)` samples statically), yet exact-real SGD at *any* positive step size `η > 0` requires `ST = Ω(2^{3n/4} n^{1/4})` (Thm. 3.1, Prop. 3.2), alongside a succinct `TC⁰` target (Prop. 3.4) and a finite-state parity rounding bound (Thm. 5.1). *(General narrow-width Q1 remains open.)*
- **Core machinery:** Polynomial sign-pattern counting paired with univariate Pfaffian zero bounds across the step-size continuum `η ∈ (0, ∞)`.

---

### Paper 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF (22 pp.)](papers/07_mean_field_transformers_traps.pdf) · *Mean-field theory · Herty & Liu (2026), Section 10 & Remark 8.8*

**Global convergence does not survive the jump from one mean-field attention layer to deep weight-shared Transformers—including a `W₂` local minimum that no fixed diffusion level can erase.**

- **Lineage:** Mean-field theory (Chizat & Bach, NeurIPS 2018; Mei–Montanari–Nguyen, PNAS 2018) established global convergence for wide shallow networks; Herty & Liu (2026) extended it to a single mean-field attention layer, but obtained only local results for continuous-depth Transformers sharing one head law across depth.
- **Results:** Three independent obstructions break unrestricted global convergence: (1) two unequal-mass scalar tokens yield a `W_∞`-open basin of smooth densities with strictly positive initial NTK collapsing to a nonzero-risk trap despite a reachable zero-risk target (Thm. 3); (2) a 3D resonant `2π` rotation hits a suboptimal saddle and rules out convexification by any smooth invertible headwise reparameterization (Thm. 5, Cor. 6); (3) small weight decay creates a strict nonglobal `W₂` local minimum persisting at **every fixed diffusion level `β ≥ 0`** (Thm. 7). Global convergence returns under monotone scalar readout or large weight-decay curvature (Props. 8 & 10, Thm. 9).
- **Core machinery:** Quadratic active-softmax cancellation + exact mean / Ornstein–Uhlenbeck free-energy decoupling + accumulated directional kernel scaling.

---

### Paper 8 — The Price of Independence in Learning Juntas
[PDF (27 pp.)](papers/08_price_of_independence_juntas.pdf) · *Uniform-distribution hardness · Blum (COLT 2003) · Bshouty et al. (FOCS 2003) · Vardi (2026)*

**Replacing a uniform random walk with independent uniform examples turns `log n`-junta and decision-tree learning from polynomial time to computationally intractable under standard subexponential LWE.**

- **Lineage:** Bshouty et al. (FOCS 2003) showed polynomial-size decision trees and DNF formulas are efficiently learnable from a uniform random walk, while **Blum (COLT 2003)** asked whether `log n`- or `log log n`-juntas can be learned efficiently from independent uniform examples. Vardi (2026) proved distribution-free LWE hardness; moving to independent unbiased uniform bits remained open for 23 years.
- **Results:** Under standard subexponential LWE (`H_β`, `β > 1/2`), no polynomial-time (even improper) learner succeeds on `⌊log n⌋`-juntas, `n`-leaf trees, or `n`-term DNFs from independent uniform examples; under `H₁`, even `n^{o(log n / (log log n)²)}` time is impossible, and pairwise correlation `ρ = 2^{-⌊r^α⌋}` exhibits nearly matching `2^{O(r^{1+α})}` upper and `2^{Ω(r^{1+α}/(log r)²)}` lower bounds (Thms. 2.1–2.2). Under a separate low-noise sparse parity assumption (`S`), `⌊log log n⌋`-juntas and arbitrarily slowly growing trees/DNFs are hard, `Θ((log n)²)` membership queries are necessary and sufficient alongside polynomial samples (Thm. 4.1, Cor. 4.2), and majorities of disjoint parities obey the tight sample–time exponent `max{√r, r/s}` at budget `nˢ` (Thm. 3.1). Section 5 links `n^{o(r)}` junta learning to interleaved syndrome decoding under binary LPN and an average-case decoding conjecture (`I`).
- **Core machinery:** Power-of-two exact affine transport converting nine noisy LWE equations into one noiseless uniform cube example via a `det = 1` quadratic push-in map and random shears (App. C), majority-preserving binary bases with Neumann-series balancing (Sec. 3.1), and a Fourier-witness barrier explaining why arithmetic constructions stop short of linear exponents (App. E).

---

### Paper 9 — The Cost of Returning a Decision Tree under the Uniform Distribution
[PDF (78 pp.)](papers/09_cost_of_returning_decision_tree.pdf) · *COLT 2022 Open Problem (Blanc, Lange, Qiao, & Tan)*

**Predicting a decision tree from uniform membership queries takes polynomial time, yet returning an explicit tree—even with arbitrary polynomial size blowup—solves `k × k` Grid Clique in `2^{O(k)}` and arbitrary-width SAT in subexponential time.**

- **Lineage:** Kushilevitz & Mansour (1993) gave a polynomial-time *improper* uniform-distribution learner for `s`-leaf decision trees with membership queries, and Blanc et al. (FOCS 2021) gave an almost-polynomial `n^{O(log log n)}` proper learner. At **COLT 2022**, Blanc, Lange, Qiao, and Tan asked whether proper learning is possible in `poly(n, s, 1/ε)` time; prior hardness results (Koch et al., 2023, 2024) held only in the distribution-free model.
- **Results:** A polynomial-time proper learner—allowing arbitrary polynomial output-tree growth—implies one-sided randomized `2^{O(k)}` search for `k × k` Grid Clique, `2^{O(v log(2q)/log(2+v))}` search for binary CSPs, and `2^{o(N)}` search for arbitrary-width SAT with `2^{o(N)}` clauses, bypassing fixed-width ETH (Thm. 1.1). Under the randomized grid-clique hypothesis (RGCH), the trivial dimension regime `n = O(D)` (`D = log₂ s`) is sharp against every unbounded enlargement `n ≤ D g(D)` at error `1/s` (matching `2^{Θ(D log(2+n/D))}`, Thm. 1.2), and no polynomial-time learner can guarantee error `1/s` with `O(D(log D)^C)` expected input probes—even for branching programs (Cor. 2.2). Algorithmically, relative minority-mass pruning yields a `poly(n) 2^{O(D^{3/2})}` proper learner at error `1/s` (improving on `2^{O(D²)}`) and polynomial time under bounded variable recurrence `r(T) = O(D/log D)` (Thm. 1.3). Appendices K–S refute adaptive greediness with tight `Θ_β(D² u)` (general) and `Θ_β((Du)^{3/2})` (monotone) greedy bounds and joint influence-plus-certificate barriers (Thms. 4.1, S.1). *(Fixed constant error `ε₀` yields a separate approximate-CSP implication in Thm. D.1; whether Grid Clique follows at fixed error remains open.)*
- **Core machinery:** Single-path witness extraction without a union bound over DNF terms (Lem. 2.1), erasure-code batch recovery + mutual-information seed bounding + tournament-loser marker charging (Apps. B–E), and multi-round relative-error tree assembly (Apps. F–I).

---

## Quick Verification (Lean 4)

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html), Git, and Python 3.10+, then run from the repository root:

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

Pass `--offline` after the first cached run. The script reassembles the four-chunk LRAT certificate byte-for-byte with SHA-256 verification, builds the main project and A.4 check, verifies all frozen hashes, and prints axioms for all 51 public statements. On low-memory machines, set `LEAN_NUM_THREADS=2`.

## Repository Navigation

| Location | Contents |
| --- | --- |
| [`papers/`](papers/) | All 9 preprint PDFs (Papers 1–9) |
| [`PublicInterface/`](PublicInterface/) | 2 short Lean 4 entry points (51 exported statements) |
| [`LeanPapers/`](LeanPapers/) | Frozen main Lean 4 sources and finite certificates |
| [`verification/`](verification/) | Standalone A.4 ZFC-independence proof (pinned Flypitch) |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | Verification scripts, frozen SHA-256 hashes, and README figures |

## Citation & Licensing

Cite the formalization archive via [CITATION.cff](CITATION.cff), or cite individual preprints and theorem numbers with the repository version used for verification. Original code and Lean proofs: [MIT](LICENSE) · Original documentation and preprints: CC BY 4.0 · Pinned Flypitch: Apache-2.0 ([LICENSES/README.md](LICENSES/README.md)).
