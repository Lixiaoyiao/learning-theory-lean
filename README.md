<div align="center">

# Machine Learning Theory Open Problems in Lean 4

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

**English** · [简体中文](README.zh-CN.md) · [Public Interfaces](PublicInterface/) · [Coverage & Scope](docs/COVERAGE.md) · [Errata](docs/ERRATA.md)

</div>

---

Welcome. This repository holds **seven AI-assisted preprints** tackling open problems in machine learning theory, together with full **Lean 4 formalizations** of the two flagship papers (**17,621 audited theorem declarations, `0 sorryAx`**).

Here is the quick version of what is inside. The first two papers go straight after official **COLT open-problem notes**—an **18-year-old** halfspace learning question from **COLT 2008**, and the **seven-part** direct-sums agenda from **COLT 2024**. For both of them, we didn't just write down paper proofs; we formalized their core theorems end to end in Lean 4.29.1 so a computer checks every step.

The other five papers are currently PDF-only preprints (not yet formalized in Lean). They go after questions people in the field genuinely care about right now: why deterministic diffusion samplers like DDIM still lack clean Jacobian-free theory, whether a smooth neural-style mirror flow can drive loss to zero yet keep spinning forever without picking a limit direction, why AdamW structurally trails SignSGD and Lion under heavy-tailed LLM noise, how wide the gap is between what a ReLU network can represent and what SGD can reach, and why deep weight-shared mean-field Transformers get trapped even under diffusion.

If you are short on time, scan the table below and jump straight to whichever problem catches your eye.

### Quick Map of the Seven Papers

| # | Paper & Where the Problem Comes From | What Actually Happened | Status |
| :---: | --- | --- | :---: |
| **1** | **[Direct Sums in Learning Theory](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 Open Problem (Hanneke–Moran–Waknine)</sub> | Answers all seven questions in the COLT 2024 note. Two real surprises: just **5 points** give a class whose DS dimension jumps from `2` to `5` under squaring (refuting two prior claims in the note), and one fixed-marginal question turns out to be **independent of ZFC**—proved inside Lean via Flypitch. | **Lean 4 Verified** |
| **2** | **[Agnostic Learning via Low-Rank Cuts](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 Open Problem (Gopalan–Kalai–Klivans)</sub> | Closes an **18-year** gap on the uniform Boolean cube: learns halfspaces agnostically in `poly(n, 1/ε)` time with membership queries and **zero test-time queries**, using a matrix-chain SVD sweep, and decouples `1/ε` from the term-count exponent for bounded-read DNF. | **Lean 4 Verified** |
| **3** | **[Deterministic Diffusion Sampling](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / PF-ODE · Mirafzali & Marinescu (2026), Prob. III.3</sub> | Explains why small score error alone isn't enough for DDIM or PF-ODE (clean `W₁` still breaks on a circle), then shows a single ReLU path budget restores **ambient-dimension-free `W₂` rates**—and uncovers a sharp phase transition right at `L = 1`. | PDF Preprint |
| **4** | **[Winding Mirror Flow](papers/04_winding_mirror_flow.pdf)**<br><sub>Implicit bias · Jacobs & Montúfar (NeurIPS 2026)</sub> | Shows KKT stationarity survives for subquadratic horizons `1 < p < 2`, yet directional convergence breaks: at `p = 4/3` in ℝ³³, a globally smooth, strictly convex, definable mirror drives loss to zero while the normalized weights orbit a circle **forever**. | PDF Preprint |
| **5** | **[Heavy-Tail Rate Separation for AdamW](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>LLM optimization · Yu et al. (2026) Open Problem</sub> | Answers the heavy-tail AdamW question in the negative: one shared scalar stabilizer `ε_t` cannot handle incompatible noise scales at once, leaving a polynomial rate gap behind SignSGD/Lion even if `(γ_t, ε_t)` adapt *after* seeing the current gradient. | PDF Preprint |
| **6** | **[ReLU Capacity vs. SGD Reachability](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 Invited Open Problem Q1 (Feldman–Kamath–Srebro)</sub> | Proves the conjectured linear dimension bound in wide fixed-depth ReLU nets, while exposing a **`2^{n/4} / poly(n)` exponential gap** between what a single ReLU architecture can store statically and what exact-real SGD can reach at *any* constant step size `η > 0`. | PDF Preprint |
| **7** | **[Traps in Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf)**<br><sub>Mean-field dynamics · Herty & Liu (2026)</sub> | Shows global convergence breaks when moving from one mean-field attention layer to deep weight-shared Transformers—via positive-NTK softmax traps, a rotation blocking any smooth headwise convexification, and a strict `W₂` local minimum surviving **every** diffusion level `β ≥ 0`. | PDF Preprint |

> [!NOTE]
> **A Candid Note on AI, Verification, and Checking Our Work**
>
> All seven manuscripts and the Lean 4 proofs were built through AI-assisted research workflows (disclosed inside each PDF, typeset as author-attributed preprints).
> - **What the machine checked:** Full build on **Lean 4.29.1 + mathlib v4.29.1** across **4,533 Lake jobs**, auditing **17,621 theorem declarations with `0 sorryAx`** and printing exact axiom dependencies for **51 public interface statements** ([AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)). The standalone A.4 ZFC-independence check uses only the three standard Lean axioms; finite DS combinatorial certificates use `native_decide` and bitvector checks, all logged openly.
> - **Lean actually caught real edge cases:** Translating long proofs into Lean wasn't just rubber-stamping—it surfaced subtle measure-theoretic and spectral pitfalls (like a counterexample showing singleton-measurable labels don't automatically make label equality measurable), all written down in [docs/ERRATA.md](docs/ERRATA.md).
> - **Please audit the statements, not just the proof scripts:** Lean certifies that a theorem follows from its stated assumptions, not that an encoded assumption matches every reader's convention. If you spot a gap or mismatch, open an Issue or PR—start with the two short entry files in [`PublicInterface/`](PublicInterface/) and [docs/COVERAGE.md](docs/COVERAGE.md).

<details>
<summary>Baseline vs. full release build numbers</summary>

- **Frozen baseline:** 759 Lean source files / 3,871 Lake tasks (11,800 main theorems) + separate 624-module A.4 Flypitch check (5,821 theorems) = **17,621 theorems, `0 sorryAx`**.
- **Full release verification (`scripts/verify.sh` / `verify.ps1`):** 4,533 Lake jobs covering the baseline, vendored libraries, A.4, and both `PublicInterface/` facades (51 exported statements).

</details>

---

## 1. The Two Lean 4 Verified Flagships

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean Public Interface](PublicInterface/DirectSumsMain.lean) · [COLT 2024 Open-Problem Note](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

You have probably seen the "direct sum" question in complexity theory: if you have to solve `r` independent copies of a task at once, does the difficulty simply scale by `r`, or can a joint algorithm save work—or even get tripped up? At **COLT 2024**, Hanneke, Moran, and Waknine brought this question systematically into statistical learning theory in a five-page open-problem note listing seven interlocking questions, from error curves and uniform convergence to list-PAC width and four combinatorial dimensions.

We worked through **all seven questions** and verified the core theorems in Lean 4. Two findings genuinely surprised even us. First, ordinary Daniely–Shalev-Shwartz (DS) dimension is **not subadditive**: on just **5 input points**, three overlapping bipartite 6-cycles produce a 108-function class with `DS(F) = 2` whose independent square jumps to `DS(F ⊗ F) = 5`—so `2 + 2` turns into `5`—and along the way we refute two prior propositions stated in the COLT 2024 note (Propositions 2 and 3(2)). Second, whether joint learning beats independent learning under a fixed input marginal turns out to be **independent of ZFC**, and we verified that independence theorem inside Lean as well using a pinned Flypitch forcing library (`5,821` theorems, three standard axioms only).

<p align="center">
  <img src="assets/ds_cycles.png" alt="Three bipartite 6-cycles and positive overlap table realizing DS(F)=2 and DS(F⊗F)=5 on five points" width="88%" />
  <br />
  <sub><em>The 5-point, 108-function surprise (Theorem 7.1): three overlapping 6-cycles keep each factor at <code>DS(F) = 2</code>, yet push the independent square up to <code>DS(F ⊗ F) = 5</code>—machine-checked in Lean 4.</em></sub>
</p>

| COLT 2024 Question | What We Proved & Exact Lean Scope |
| --- | --- |
| **§3.1** · Realizable risk | **Linear-capped scaling `R_{H^r}(n) ≍ min(1, r R_H(n))` (Thm. 2.1)** for both finite and infinite DS.<br><sub>*Scope:* Whole-vector loss, independent factors, IID rows (within-row dependence allowed), finite-sample a.s. realizability. Discrete models discharge admissibility automatically; general measurable models assume measurable one-inclusion and single-example rules.</sub> |
| **Q1** · Fixed marginal | **Joint savings in ZFC + formal ZFC independence (Thm. 2.2, App. A).** Savings hold in both targetwise and jointly Borel models; fixed-marginal IID separation is independent of ZFC (random-real marked circle vs. CH collapse).<br><sub>*Scope:* Targetwise and jointly Borel conventions stated separately. A.4 proves independence of an explicit closed first-order ZFC sentence via countable separating generators (three standard Lean axioms).</sub> |
| **Q2** · Uniform convergence | **Sharp `Θ(rd log(2r))` product Graph-dimension blowup (Thm. 4.1)**—already forced at `d = 1`—and sharp lower endpoint `max(d, r(d − 1))`.<br><sub>*Scope:* Finite-trace combinatorial bounds are unconditional; general measure deviation assumes measurable losses with a countable pointwise loss core.</sub> |
| **Q3** · Agnostic risk | **Log-free multiclass minimax rate `min(1, DS(H)/n + √(Ndim(H)/n))` and sharp `min(r, √n)` amplification (Thms. 3.1–3.2, Cor. 3.3).** Identical single-task curves can diverge in products; the worst-case Cayley-frame witness is built inside Lean.<br><sub>*Scope:* General measurable rate assumes measurable one-inclusion and finite-trace selection; amplification upper bound assumes admissibility for the class and its power.</sub> |
| **Q4** · PAC list width | **Exact product law `K(⊗ Hᵢ) = ∏ K(Hᵢ)` (Thm. 5.1(a))** for any finite family of independent nondegenerate factors.<br><sub>*Scope:* Discrete PMF PAC model.</sub> |
| **Q5** · Compression → PAC | **Exact achievable spectrum `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}` (Thm. 5.1(b))** from marginal compression widths `a, b`.<br><sub>*Scope:* Discrete PMF model; witnesses are total classes on countable discrete domains and labels.</sub> |
| **Q6** · Four dimensions | **Linear two-factor scaling, `(2, 2) → 5` DS superadditivity, exact `M(1,b)=b+1`, `M(2,b)=b+3`, and cross-rank threshold `q = kℓ` (Thm. 4.1, Prop. 4.2, Thms. 6.1–6.2, 7.1–7.2).** Refutes COLT 2024 Props. 2 and 3(2); proves exact anchored Natarajan/Littlestone formulas and high-rank exact additivity.<br><sub>*Scope:* Finite combinatorial certificates use `native_decide` and bitvector verification, logged in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt).</sub> |

*What is still open:* In the [companion COLT 2024 paper](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27) (Appendix C, Q6), general endpoints for product **compression** width are proved sharp, while independent `(2, 2) → 3` compression remains open; for ordinary DS dimension, `M(3, 3)` is narrowed to `{7, 8}` with the exact number still open.

---

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean Public Interface](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 Open-Problem Note](https://www.cs.utexas.edu/~klivans/q3a.pdf)

Given arbitrarily noisy labels on the Boolean cube, finding a classifier nearly as good as the best linear separator (halfspace) has been a touchstone of computational learning theory since Kearns–Schapire–Sellie (1994) and Kalai–Klivans–Mansour–Servedio (2008). Back at **COLT 2008**, Gopalan, Kalai, and Klivans asked a clean question: if the learner is allowed to query labels on inputs it chooses (membership queries), can you learn halfspaces agnostically on the uniform cube in time `poly(n, 1/ε)`?

That question stayed open for **18 years**. Every approach—from `L₁` polynomial regression (`n^{O(ε⁻² log(1/ε))}`) all the way to De, Mossel, Nadimpalli, and Neeman's 2026 proper learner (`2^{O(ε⁻¹⁴ log(1/ε))}`)—still paid an exponential price in `1/ε`. We took a completely different route. Instead of polynomial regression or Fourier search, slice a halfspace's truth table between its first `j` bits and remaining `n − j` bits: the resulting giant matrix is **approximately low-rank at every cut**. Querying two independent prefixes against one **shared random suffix** gives an unbiased, unit-variance covariance estimator, letting us sweep left to right like a classical tensor-train / matrix-chain SVD. That solves the 18-year COLT 2008 halfspace question in `poly(n, 1/ε)` time—and once training finishes, the saved predictor evaluates new points with **zero test-time queries**.

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="Shared-suffix covariance estimation, top-K spectral retention, and stored matrix-chain evaluator" width="88%" />
  <br />
  <sub><em>How the sweep works (Figure 2): (a) two prefixes paired with one shared random suffix estimate a tiny covariance with unit variance; (b) keeping the top <code>K</code> directions avoids reading the exponential truth table; (c) saving the orthogonal transitions gives a standalone 0-query predictor.</em></sub>
</p>

| Manuscript Entry | What We Proved & Exact Lean Scope |
| --- | --- |
| **Theorem 1.1** · Agnostic halfspaces | **Solves the 18-year COLT 2008 halfspace question in `poly(n, 1/ε)` serial time.** Reaches error `OPT + ε` (prob. `≥ 2/3`) against arbitrary Boolean targets with **zero test-time queries**.<br><sub>*Scope:* Verifies the asymptotic joint polynomial-time guarantee in serial query, random-bit, and bit-operation costs; the specific numeric exponents in equation (8) are outside this release's exact alignment ([ERRATA.md](docs/ERRATA.md)).</sub> |
| **Remark 3.2** · Combinations | **Extends to arbitrary Boolean combinations of any fixed number `b` of halfspaces** in joint `poly(n, 1/ε)` time.<br><sub>*Scope:* Verified end to end for fixed constant `b`.</sub> |
| **Theorem 1.2** · Bounded-read DNF | **Pulls `1/ε` out of the exponent on `s`:** learns `s`-term DNF read-`r` outside `≤ k` unknown coordinates in `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` via root-of-unity markers and tilted `L⁴` tree summation.<br><sub>*Scope:* Charges normalized dyadic accuracy bit-length and covers the zero-dimensional constant case.</sub> |
| **Theorem 2.2** · General framework | **A general uniform-cube agnostic learner for low cut-rank classes**, pairing matrix-chain sweeps with Feldman fixed-marginal boosting.<br><sub>*Scope:* Assumes a known variable order and a rank-`R` cutwise `L²` approximation guarantee.</sub> |

*What is still open:* The main COLT 2008 question—joint polynomial-time agnostic learning of **general polynomial-size DNF**—and **proper** joint polynomial-time agnostic learning of halfspaces remain open.

---

## 2. Five Additional AI-Assisted Preprints (PDF Only)

> [!IMPORTANT]
> **Honest status check:** Papers 3–7 are **PDF-only preprints** for now—they haven't been formalized in Lean 4 or peer-reviewed yet. Everything below describes what the manuscripts themselves prove; skeptical reads, counterexamples, and bug reports are very welcome.

---

### Paper 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF (25 pp.)](papers/03_deterministic_diffusion_sampling.pdf) · *DDIM / PF-ODE theory · Mirafzali & Marinescu (2026), Problem III.3*

If you have used modern diffusion models for images or video, you know that fast samplers almost always use deterministic solvers like **DDIM** (Song et al., ICLR 2021) or the **probability flow ODE** (Song et al., ICLR 2021) rather than noisy DDPM. Theory, however, has long been stuck in an awkward split: stochastic DDPM injects fresh noise at every step that forgives small score errors (so Girsanov-style `L²` bounds work cleanly), whereas a deterministic sampler evaluates the network along its own drifting trajectory. Existing deterministic proofs usually had to assume you also learned the **score Jacobian** accurately—an assumption training never enforces. Mirafzali and Marinescu highlighted this exact gap as **Problem III.3** in their 2026 survey on flow and diffusion models.

In this paper, we settle both sides of the story:
- **First, the cold shower:** Small score-value error really isn't enough on its own. Even on a simple unit circle, arbitrarily tiny score error still lets *every* DDIM grid (`N ≥ 2`, Thm. 2) and even a smooth continuous-time PF-ODE "moving wall" (`L^q` score error vanishing for every `q < ∞`, clean `W₁ > 0.3169`, Thm. 3) push mass off the manifold by a constant amount.
- **Then, the clean fix:** You don't need score Jacobians after all. Adding one isometrically invariant ReLU weight path budget `B(f)` lets us combine Gaussian-orbit BV slope interpolation with a divergence identity (`−∇² log p_r ⪯ I`) that needs no log-concavity, dodging exponential Lipschitz products and delivering an **ambient-dimension-free** clean `W₂` rate `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))` for unit-ball data of covering exponent `k` (Thms. 1 & 6, Cor. 7; a matched Gaussian-average sampler even drops weight budgets altogether).
- **And the exact dividing lines:** Pure Lipschitz control hits a tight `1/√log(1/δ)` wall on circles (Thm. 8), while physical nonexpansivity `r Lip(f_r) ≤ L` splits cleanly at **`L = 1`**—below `1` clean error vanishes, above `1` constant failure comes right back.

---

### Paper 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF (31 pp.)](papers/04_winding_mirror_flow.pdf) · *Implicit bias · Jacobs & Montúfar (NeurIPS 2026)*

One of the comforting pillars of deep learning theory—built by Soudry et al. (2018), Lyu & Li (ICLR 2020), and Ji & Telgarsky (NeurIPS 2020), echoing Thom's gradient conjecture—is that under exponential loss, smooth, well-behaved (o-minimal definable) models don't just drift toward max-margin KKT points; their normalized weights settle onto **one unique limit direction**. **Jacobs and Montúfar (NeurIPS 2026)** extended that picture to mirror flows with horizon degree `p ≥ 2`, and left open what happens when you dip below quadratic to **`1 < p < 2`**.

Our answer has a real twist. The first half of the story survives: across all of `1 < p < 2`, the normalized margin still converges and every cluster direction is an `ℓ_p` hard-margin KKT point (Thm. 2.1). The second half breaks. At `p = 4/3` in **ℝ³³**, using a dual unit-ball reduction (Prop. 3.1), four 8D spherical 4-designs, an exact SDP moment lift (`c¹⁰⁰ log det` barrier), and Fenchel conjugacy, we build a globally smooth (`∇²R ≻ 0`), strictly convex, o-minimal definable (nonseparable) mirror whose trajectory drives loss to zero and margin to a positive limit—yet **never stops turning**, winding around an embedded circle forever on a double-exponential clock (`log log t = 3 c^(-κ) + O(1)`, Thm. 1.1). We also map out where directional convergence comes back: Euclidean quadratic regularization, exact powers, **every** 2D definable flow, generic linear tilts, and strongly convex norm scores. *(Separable definable subquadratic mirrors remain open.)*

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="Projection of the main block spiraling onto an embedded limit circle and clock-scaled distance decay" width="88%" />
  <br />
  <sub><em>Loss goes to zero, yet the weights never settle on a direction (Paper 4, Figure 1): (a) at <code>p = 4/3</code>, the leading orbit winds indefinitely around the KKT circle while auxiliary blocks vanish; (b) clock-scaled <code>ℓ_p</code> distance settles onto <code>3^{1/p}</code>.</em></sub>
</p>

---

### Paper 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF (25 pp.)](papers/05_adamw_heavy_tail_separation.pdf) · *LLM optimization · Yu, Tao, Wan, Luo, & Zhang (2026) Open Problem*

Almost everyone pretraining large language models reaches for **AdamW** (Loshchilov & Hutter, ICLR 2019). Meanwhile, empirical measurements show that LLM stochastic gradients are often **heavy-tailed**—meaning their variance can be infinite, with only `1 < p < 2` moments bounded (Zhang et al., NeurIPS 2020). Under those heavy tails, simpler sign-based methods like SignSGD and Lion already achieve a clean dimension-uniform rate `O(T^{-(p-1)/(3p-2)})`. That led Yu et al. (2026) to pose a direct open problem: can AdamW match that rate by tuning its learning rate and denominator stabilizer `ε_t`?

Our answer is **no, and the bottleneck is structural**. At batch size 1 and zero weight decay, replicating a simple objective across three mismatched coordinate scales (`D ≫ N ≫ 1`, keeping total curvature and noise budgets fixed at `Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`) puts AdamW's single shared scalar stabilizer `ε_t` in an impossible bind—it cannot guard incompatible noise scales at the same time. For every `1 < p < 2` and every fixed momentum pair `(β₁, β₂) ∈ [0, 1)²`, AdamW suffers a strict polynomial rate gap behind SignSGD/Lion (for instance at `p = 3/2`, stuck at `Ω(T⁻ˢ)` for every `1/6 < s < 1/5`, compared with SignSGD/Lion's `1/5`)—even if you let `(γ_t, E_t)` adapt **after seeing the current gradient `g_t`** (Thm. 3.1). Even better, in the standard regime `0 ≤ β₁ ≤ β₂ < 1`, you don't even need an adversarial oracle: a single fixed IID additive noise law in `O(T⁴)` dimensions already forces the same gap (Cor. 3.2, Prop. 3.3).

---

### Paper 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF (31 pp.)](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 Invited Open Problem Q1 (Feldman, Kamath, & Srebro)*

What actually makes deep learning trained by SGD stronger than linear models? In their **COLT 2026 Invited Open Problem**, Feldman, Kamath, and Srebro pointed out something striking: essentially every known separation between neural networks and linear methods relies on a carefully chosen input distribution. So in Open Question 1 they asked: if an `S`-parameter ReLU network learns a concept class `ℋ` in `T` steps of distribution-free SGD, must `ℋ` really have low linear dimension complexity `dc(ℋ) ≲ ST`?

We come at this question from both sides:
- **Where the conjecture holds:** Once depth is fixed (`d ≥ 8`) and the network is wide enough (`m ≥ C_d(B⁴ + nB)`, `B = η m T`), the answer is **yes**—distribution-free SGD forces an exact shared linear representation of dimension `O_d(nB) ≤ O'_d(ST)`, and the regime isn't vacuous since signed coordinate functions `{±x_i}` are learnable inside it (Thm. 4.1, Prop. 4.2).
- **A steep gap between capacity and reachability:** Separate from linear representations, what a ReLU network can *store* and what SGD can *reach* are separated by a **`2^{n/4} / poly(n)` exponential gap**. We construct `2^{⌊3n/4⌋}` Boolean tables that all fit statically inside one ReLU architecture of just `S = O(n² 2^{n/2})` weights (`O_ε(n)` samples for a static learner), yet exact-real SGD—at **any** positive constant step size `η > 0`—needs `ST = Ω(2^{3n/4} n^{1/4})` (Thm. 3.1, Prop. 3.2). The proof pairs polynomial sign-pattern counting with univariate Pfaffian zero bounds across the entire step-size line `η ∈ (0, ∞)`. We also give a succinct `TC⁰` ReLU target (Prop. 3.4) and a finite-state parity rounding bound (Thm. 5.1). *(The general narrow-width case of COLT 2026 Q1 remains open.)*

---

### Paper 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF (22 pp.)](papers/07_mean_field_transformers_traps.pdf) · *Mean-field theory · Herty & Liu (2026), Section 10 & Remark 8.8*

One of the nicest insights from mean-field theory (Chizat & Bach, NeurIPS 2018; Mei, Montanari, & Nguyen, PNAS 2018) is that wide shallow networks can bypass local minima and converge globally under gradient flow. Herty and Liu (2026) recently carried that global convergence result over to a **single** mean-field attention layer, but once they stacked it into a deep continuous-depth Transformer sharing one head distribution across depth (looped / weight-tied attention), they could only prove local convergence—leaving global convergence open.

We show that **global convergence does not carry over**, for three completely separate reasons:
1. **Smooth, positive-NTK initializations still get trapped (Thm. 3):** On just two unequal-mass scalar tokens, active nonuniform softmax cancels the first-order pooled response while training suppresses the second-order coordinate—so a `W_∞`-open basin of smooth densities with strictly positive initial NTK collapses to positive risk even though a zero-risk head law exists.
2. **No smooth headwise change of coordinates can make it convex (Thm. 5, Cor. 6):** A full `2π` resonant rotation in 3D lands on a suboptimal saddle and provably rules out convexifying the landscape via any smooth invertible headwise reparameterization.
3. **A local minimum that diffusion cannot wash away (Thm. 7):** People often expect Langevin diffusion noise to smooth out shallow traps. Using an exact decoupling between the mean and Ornstein–Uhlenbeck fluctuations, we construct a strict nonglobal `W₂` local minimum under small weight decay that survives at **every fixed diffusion level `β ≥ 0`**.

To round out the picture, we also pinpoint when global convergence comes back: monotone two-token scalar readouts and dominating weight-decay curvature (Props. 8 & 10, Thm. 9).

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
| [`papers/`](papers/) | All 7 preprint PDFs (Papers 1–7) |
| [`PublicInterface/`](PublicInterface/) | 2 short Lean 4 entry points (51 exported statements) |
| [`LeanPapers/`](LeanPapers/) | Frozen main Lean 4 sources and finite certificates |
| [`verification/`](verification/) | Standalone A.4 ZFC-independence proof (pinned Flypitch) |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | Verification scripts, frozen SHA-256 hashes, and README figures |

## Citation & Licensing

Cite the formalization archive via [CITATION.cff](CITATION.cff), or cite individual preprints and theorem numbers together with the repository version used for verification. Original code and Lean proofs: [MIT](LICENSE) · Original documentation and preprints: CC BY 4.0 · Pinned Flypitch: Apache-2.0 ([LICENSES/README.md](LICENSES/README.md)).
