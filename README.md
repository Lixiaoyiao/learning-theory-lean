<div align="center">

# Machine Learning Theory Open Problems in Lean 4

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

**English** · [简体中文](README.zh-CN.md) · [Public Interfaces](PublicInterface/) · [Coverage & Scope](docs/COVERAGE.md) · [Errata](docs/ERRATA.md)

</div>

---

**Seven AI-assisted theory preprints taking on seven hard open problems in modern machine learning—led by two official COLT open-problem breakthroughs verified end to end in Lean 4 (`17,621` theorems, `0 sorry`).**

Two of the papers crack open official **COLT open-problem notes**—an **18-year-old** halfspace learning question from COLT 2008 and the **7-part** Direct Sums agenda from COLT 2024—and back their core theorems with full Lean 4.29.1 machine proofs. The other five preprints (PDF-only for now) attack five sharp 2026 open problems in diffusion sampling, mirror flow, heavy-tailed AdamW, ReLU SGD reachability, and deep mean-field Transformers.

### The Scoreboard at a Glance

| # | Target Open Problem | The Headline Result (Plain English) | Status |
| :---: | --- | --- | :---: |
| **1** | **[COLT 2024 Direct Sums](papers/01_direct_sums_learning_theory.pdf)**<br><sub>Hanneke–Moran–Waknine (7 questions)</sub> | **7-for-7 sweep—and `2 + 2` explodes to `5`.** Solves all seven questions (exact list-width multiplication, log-free multiclass rates, ZFC independence via Flypitch), builds a **5-point class** whose DS dimension jumps from `2` to `5` under squaring, and refutes two propositions from the original COLT note. | **Lean 4 Verified** |
| **2** | **[COLT 2008 Halfspaces](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>Gopalan–Kalai–Klivans (18 yrs open)</sub> | **Cracks the 18-year `poly(n, 1/ε)` barrier.** Agnostically learns halfspaces on the Boolean cube in joint polynomial time with **0 test-time queries** via a matrix-chain SVD sweep—and breaks the Fourier exponent coupling for bounded-read DNF. | **Lean 4 Verified** |
| **3** | **[Deterministic Diffusion](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>Mirafzali & Marinescu (2026), Prob. III.3</sub> | **Why DDIM breaks—and how to save it without Jacobians.** Proves tiny score error alone still wrecks DDIM and PF-ODE on a circle; adds one invariant ReLU path budget to get **ambient-dimension-free `W₂` rates** and uncovers a sharp `L = 1` phase transition. | PDF Preprint |
| **4** | **[Subquadratic Mirror Flow](papers/04_winding_mirror_flow.pdf)**<br><sub>Jacobs & Montúfar (2026), Sec. 6</sub> | **Loss hits zero, margin converges—yet the direction spins forever.** Proves KKT stationarity throughout `1 < p < 2`, then constructs a globally smooth, strictly convex, definable mirror in ℝ³³ (`p = 4/3`) whose normalized weights orbit a circle **forever**. | PDF Preprint |
| **5** | **[Heavy-Tail AdamW](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>Yu et al. (2026), Open Problem</sub> | **Why AdamW structurally loses to SignSGD / Lion under heavy tails.** Proves an unavoidable polynomial rate gap—even if learning rate and stabilizer `ε_t` adapt *after* seeing the current gradient. One scalar `ε_t` simply cannot guard two noise scales at once. | PDF Preprint |
| **6** | **[ReLU vs. SGD Reachability](papers/06_relu_sgd_reachability.pdf)**<br><sub>Feldman–Kamath–Srebro, COLT 2026 Q1</sub> | **The network can represent it, but SGD can never reach it (`2^{n/4}` gap).** Proves the conjectured linear dimension bound in wide fixed-depth nets, yet shows an **exponential gap** between static ReLU capacity and exact-real SGD at *any* step size `η > 0`. | PDF Preprint |
| **7** | **[Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf)**<br><sub>Herty & Liu (2026), Sec. 10</sub> | **Looped Transformers hit traps even diffusion cannot wash away.** Exhibits positive-NTK active-softmax traps, a resonant rotation killing any smooth headwise convexification, and a strict `W₂` local minimum surviving **every** diffusion level `β ≥ 0`. | PDF Preprint |

> [!NOTE]
> **AI Disclosure, Machine Check & Open Audit**
>
> All seven manuscripts and the Lean 4 proofs were developed through AI-assisted research workflows (disclosed inside each PDF, typeset as attributed preprints).
> - **Verified build:** **Lean 4.29.1 + mathlib v4.29.1** · **4,533 Lake jobs** · **17,621 audited theorems, `0 sorryAx`** · **51 public interface statements** with printed axioms ([AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)). A.4 uses only the 3 standard Lean axioms; finite DS certificates use `native_decide` / bitvectors (all logged).
> - **Real bugs caught along the way:** Formalizing caught genuine measure-theoretic and spectral subtleties (e.g., singleton-measurable labels do not force label equality to be measurable), all documented in [docs/ERRATA.md](docs/ERRATA.md).
> - **Check the statements yourself:** Lean checks proofs against the stated hypotheses. Skeptical audits comparing our Lean statements to the PDFs and original COLT notes are very welcome via Issues/PRs—start with [`PublicInterface/`](PublicInterface/) and [docs/COVERAGE.md](docs/COVERAGE.md).

<details>
<summary>Baseline vs. full release build numbers</summary>

- **Frozen baseline:** 759 Lean files / 3,871 Lake tasks (11,800 main theorems) + separate 624-module A.4 Flypitch check (5,821 theorems) = **17,621 theorems, `0 sorryAx`**.
- **Full release verification (`scripts/verify.sh` / `verify.ps1`):** 4,533 Lake jobs covering baseline, vendored deps, A.4, and both `PublicInterface/` facades (51 exported statements).

</details>

---

## 1. Lean 4 Verified Flagships (2 Papers)

### Paper 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[Preprint PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean Public Interface](PublicInterface/DirectSumsMain.lean) · [Original COLT 2024 Note](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**The question:** Train on `r` independent learning tasks at once and get scored strictly on predicting the **entire vector** right. Does the problem scale cleanly, or can tasks secretly help—or sabotage—each other?

**Why it hits hard:** We sweep **all 7 questions** of Hanneke–Moran–Waknine (COLT 2024) in Lean 4—and uncover two genuine mathematical shocks. First, ordinary DS dimension is **strictly superadditive**: just **5 input points** (three interlocking 6-cycles) give `DS(F) = 2` yet `DS(F ⊗ F) = 5` (`2 + 2 < 5`!), while also refuting two unconditional claims from the original COLT note (Prop. 2 and Prop. 3(2)). Second, whether fixed-marginal joint learning beats independent learning turns out to be **independent of ZFC itself**—formally verified in Lean via Flypitch (`5,821` theorems, 3 standard axioms only).

<p align="center">
  <img src="assets/ds_cycles.png" alt="Three bipartite 6-cycles and positive overlap table realizing DS(F)=2 and DS(F⊗F)=5 on five points" width="88%" />
  <br />
  <sub><em>The 5-point, 108-function shock (Theorem 7.1): three interlocking 6-cycles keep each factor at <code>DS(F) = 2</code>, yet push the independent square to <code>DS(F ⊗ F) = 5</code>—machine-checked in Lean 4.</em></sub>
</p>

| COLT 2024 Entry | Headline Result & Verified Scope |
| --- | --- |
| **§3.1** · Realizable risk | **Exact linear-capped law `R_{H^r}(n) ≍ min(1, r R_H(n))` (Thm. 2.1)** for both finite and infinite DS.<br><sub>*Scope:* Whole-vector loss, independent factors, IID rows (within-row dependence allowed), finite-sample a.s. realizability. Discrete models auto-discharge admissibility; general measurable assumes measurable one-inclusion & single-example rules.</sub> |
| **Q1** · Fixed marginal | **Joint savings in ZFC + formal ZFC independence (Thm. 2.2, App. A).** Savings hold in both targetwise and jointly Borel models; fixed-marginal IID separation is **independent of ZFC** (random-real marked circle vs. CH collapse).<br><sub>*Scope:* Targetwise & jointly Borel stated separately. A.4 proves independence of an explicit closed first-order ZFC sentence via countable separating generators (3 standard Lean axioms).</sub> |
| **Q2** · Uniform convergence | **Sharp `Θ(rd log(2r))` product Graph-dimension blowup (Thm. 4.1)**—already forced at `d = 1`—plus sharp lower endpoint `max(d, r(d − 1))`.<br><sub>*Scope:* Finite-trace bounds unconditional; general measure deviation assumes measurable losses with a countable pointwise loss core.</sub> |
| **Q3** · Agnostic risk | **Log-free multiclass minimax rate `min(1, DS(H)/n + √(Ndim(H)/n))` & sharp `min(r, √n)` amplification (Thms. 3.1–3.2, Cor. 3.3).** Equal marginal curves can still diverge in products; worst-case witness built via Cayley frames in Lean.<br><sub>*Scope:* General measurable rate uses measurable one-inclusion & finite-trace selection; amplification upper bound assumes admissibility for the class and its power.</sub> |
| **Q4** · PAC list width | **Exact product law `K(⊗ Hᵢ) = ∏ K(Hᵢ)` (Thm. 5.1(a))**—zero synergy for any finite heterogeneous family.<br><sub>*Scope:* Discrete PMF PAC model.</sub> |
| **Q5** · Compression → PAC | **Exact spectrum `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}` (Thm. 5.1(b))** from marginal compression widths `a, b`.<br><sub>*Scope:* Discrete PMF model; witnesses are total classes on countable discrete domains/labels.</sub> |
| **Q6** · Four dimensions | **Linear two-factor scaling, `(2, 2) → 5` DS superadditivity, exact `M(1,b)=b+1`, `M(2,b)=b+3`, and cross-rank threshold `q = kℓ` (Thm. 4.1, Prop. 4.2, Thms. 6.1–6.2, 7.1–7.2).** Refutes COLT 2024 Prop. 2 & Prop. 3(2); proves exact anchored Natarajan/Littlestone formulas and high-rank exact additivity.<br><sub>*Scope:* Finite combinatorial certificates use `native_decide` / bitvectors, logged in [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt).</sub> |

*Kept open:* Companion COLT 2024 App. C Q6 independent **compression** width `(2, 2) → 3` (endpoints proved sharp), and exact `M(3, 3) ∈ {7, 8}`.

---

### Paper 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[Preprint PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean Public Interface](PublicInterface/LowRankCutsMain.lean) · [Original COLT 2008 Note](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**The question:** On the uniform Boolean cube `{-1, 1}ⁿ` with arbitrary noisy labels, can membership queries agnostically learn halfspaces in time `poly(n, 1/ε)`? For **18 years**, every method hit an exponential wall in `1/ε`—from `L₁` regression (`n^{O(ε⁻² log(1/ε))}`) all the way to De et al. (2026)'s additive `2^{O(ε⁻¹⁴ log(1/ε))}`.

**Why it hits hard:** We step completely around polynomial regression and Fourier search. Slice a halfspace's truth table between any prefix `x` and suffix `y` and the resulting matrix is **approximately low-rank**. Querying two random prefixes against one **shared suffix** lets us run a **classical tensor-train / matrix-chain SVD** in polynomial queries—cracking the 18-year COLT 2008 halfspace question and outputting a standalone predictor that makes **zero queries at test time**.

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="Shared-suffix covariance estimation, top-K spectral retention, and stored matrix-chain evaluator" width="88%" />
  <br />
  <sub><em>The core move (Figure 2): (a) two prefixes + one shared suffix estimate a tiny covariance with unit variance; (b) retain top <code>K</code> directions without touching the exponential table; (c) store the chain for 0-query standalone prediction.</em></sub>
</p>

| Manuscript Entry | Headline Result & Verified Scope |
| --- | --- |
| **Theorem 1.1** · Agnostic halfspaces | **Solves the COLT 2008 halfspace problem in `poly(n, 1/ε)` serial time.** Reaches `OPT + ε` (prob. `≥ 2/3`) for arbitrary Boolean labels; **0 test-time queries**.<br><sub>*Scope:* Verifies the asymptotic joint polynomial-time guarantee in serial bit/query/randomness cost; concrete exponents in eq. (8) are outside this release's alignment ([ERRATA.md](docs/ERRATA.md)).</sub> |
| **Remark 3.2** · Combinations | **Extends to arbitrary Boolean combinations of any fixed `b` halfspaces** in joint `poly(n, 1/ε)` time.<br><sub>*Scope:* Verified end to end for fixed constant `b`.</sub> |
| **Theorem 1.2** · Bounded-read DNF | **Decouples `1/ε` from the exponent on `s`:** learns `s`-term DNF read-`r` outside `≤ k` unknown hubs in `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` (via root-of-unity markers + tilted `L⁴` tree sums).<br><sub>*Scope:* Normalized dyadic accuracy bit-length charged; zero-dimensional constant case covered.</sub> |
| **Theorem 2.2** · General framework | **Turns low cut-rank geometry into a plug-and-play agnostic learner** on the uniform cube via Feldman boosting.<br><sub>*Scope:* Given variable order and rank-`R` cutwise `L²` approximation guarantee.</sub> |

*Kept open:* The main COLT 2008 question (**general poly-size DNF**) and **proper** joint poly-time agnostic halfspaces remain open.

---

## 2. Five Additional AI-Assisted Preprints (PDF Only)

> [!IMPORTANT]
> **Status:** Papers 3–7 are **PDF-only preprints**—not yet formalized in Lean 4 or externally peer-reviewed. Summaries below reflect each manuscript's claims; critical reads and counterexamples are warmly invited.

---

### Paper 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF (25 pp.)](papers/03_deterministic_diffusion_sampling.pdf) · *Mirafzali & Marinescu (2026), Problem III.3*

- **The Hook:** DDPM gets noise at every step to forgive small errors; deterministic samplers (**DDIM / PF-ODE**) fly blind along their own trajectories. Can you guarantee clean sampling *without* controlling score Jacobians? We show **no** from score values alone—then show **one ReLU path budget** flips the answer to an **ambient-dimension-free** rate.
- **Key Results:**
  - **Clean failure on a circle:** Arbitrarily tiny score error still leaves constant clean `W₁` error on *every* DDIM grid (`N ≥ 2`, Thm. 2) and even for a smooth PF-ODE "moving wall" (`W₁ > 0.3169`, `L^q` error vanishing for every `q < ∞`, Thm. 3).
  - **Dimension-free rescue:** Under invariant ReLU path budget `B(f)`, unit-ball data of covering exponent `k` hit clean `W₂ = Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))` (Thms. 1 & 6, Cor. 7); a matched Gaussian-average sampler even drops weight budgets altogether.
  - **Exact cutoffs:** Pure Lipschitz control hits a tight `1/√log(1/δ)` barrier (Thm. 8), and physical nonexpansivity `r Lip(f_r) ≤ L` has a **razor-sharp phase transition at `L = 1`**.
- **Proof Weapon:** Gaussian-orbit BV slope interpolation + a non-log-concave weighted divergence identity (`−∇² log p_r ⪯ I`) that kills exponential Lipschitz blowups.

---

### Paper 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF (31 pp.)](papers/04_winding_mirror_flow.pdf) · *Jacobs & Montúfar (2026), Section 6*

- **The Hook:** Implicit bias folklore says smooth, tame (definable) models under exponential loss converge to a *single* max-margin direction. Below quadratic mirror degree (`1 < p < 2`), **that story breaks**: loss goes to `0`, margin converges, every cluster point is KKT—yet the direction **keeps spinning around a circle forever**.
- **Key Results:**
  - **Stationarity holds everywhere (`1 < p < 2`):** Normalized margin converges and every cluster direction is an `ℓ_p` hard-margin Clarke KKT point (Thm. 2.1).
  - **The eternal spinner (Thm. 1.1):** At `p = 4/3` in **ℝ³³**, a globally smooth (`∇²R ≻ 0`), o-minimal definable (nonseparable) mirror + one homogeneous score produces a flow winding forever around an embedded circle on a double-exponential clock (`log log t = 3 c^(-κ) + O(1)`).
  - **Exact boundary:** Convergence *returns* for Euclidean quadratic regularization, exact powers, **all 2D definable flows**, generic tilts, and strongly convex norm scores. *(Separable definable subquadratic mirrors remain open.)*
- **Proof Weapon:** Compact dual unit-ball reduction (Prop. 3.1) + four 8D **spherical 4-designs** + exact SDP moment lift (`c¹⁰⁰ log det` barrier) + Fenchel conjugacy.

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="Projection of the main block spiraling onto an embedded limit circle and clock-scaled distance decay" width="88%" />
  <br />
  <sub><em>Loss → 0, yet the normalized weights never pick a limit (Paper 4, Figure 1): (a) the <code>p = 4/3</code> orbit spirals endlessly onto the full KKT circle; (b) clock-scaled <code>ℓ_p</code> distance locks onto <code>3^{1/p}</code>.</em></sub>
</p>

---

### Paper 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF (25 pp.)](papers/05_adamw_heavy_tail_separation.pdf) · *Yu, Tao, Wan, Luo, & Zhang (2026), Open Problem*

- **The Hook:** Under heavy-tailed LLM-style noise (`1 < p < 2` moments), SignSGD and Lion hit `O(T^{-(p-1)/(3p-2)})`. Can AdamW match them by tuning its learning rate and denominator offset `ε_t`? **No—even if AdamW gets to peek at the gradient before picking them.**
- **Key Results:**
  - **Clairvoyant-proof gap (Thm. 3.1):** At batch size 1 and zero weight decay, for every `1 < p < 2` and every fixed `(β₁, β₂) ∈ [0, 1)²`, AdamW is stuck at `Ω(T⁻ˢ)` down to `(p − 1)/(2p)` (at `p = 3/2`, every `1/6 < s < 1/5` vs. SignSGD/Lion's `1/5`)—even with step-adaptive `(γ_t, E_t)` chosen *after* observing `g_t`.
  - **No adversarial oracle needed (Cor. 3.2 & Prop. 3.3):** Whenever `0 ≤ β₁ ≤ β₂ < 1`, a **single fixed IID additive noise law** in `O(T⁴)` dimensions already enforces the full polynomial gap.
- **Proof Weapon:** Three-scale block replication (`D ≫ N ≫ 1`) at fixed budget (`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`) that traps one shared scalar stabilizer `E_t` between incompatible coordinate scales.

---

### Paper 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF (31 pp.)](papers/06_relu_sgd_reachability.pdf) · *Feldman, Kamath, & Srebro, COLT 2026 Invited Open Problem Q1*

- **The Hook:** Does learning with ReLU SGD force low linear dimension complexity `dc(ℋ) ≲ ST`? In wide nets, **yes**—but across architectures, **what a ReLU net can store and what SGD can reach are separated by a `2^{n/4} / poly(n)` exponential cliff**.
- **Key Results:**
  - **Positive wide regime (Thm. 4.1 & Prop. 4.2):** For depth `d ≥ 8` and width `m ≥ C_d(B⁴ + nB)` (`B = η m T`), distribution-free SGD implies exact shared linear dimension `O_d(nB) ≤ O'_d(ST)` (nonvacuous: signed coordinates `{±x_i}` are learnable).
  - **Exponential static-vs-SGD chasm (Thm. 3.1 & Prop. 3.2):** `2^{⌊3n/4⌋}` Boolean tables all fit statically in **one** ReLU net of `S = O(n² 2^{n/2})` weights (`O_ε(n)` samples statically), yet standard exact-real SGD at **any** constant step size `η > 0` requires `ST = Ω(2^{3n/4} n^{1/4})`.
  - **Extra obstructions:** Succinct `TC⁰` ReLU target beating poly-step cube SGD (Prop. 3.4) + Raz-style finite-state parity rounding boundary (Thm. 5.1). *(General narrow-width Q1 remains open.)*
- **Proof Weapon:** Polynomial sign-pattern counting paired with **univariate Pfaffian zero bounds** across the entire step-size continuum `η ∈ (0, ∞)`.

---

### Paper 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF (22 pp.)](papers/07_mean_field_transformers_traps.pdf) · *Herty & Liu (2026), Section 10 & Remark 8.8*

- **The Hook:** One mean-field attention layer converges globally; loop that same head distribution across continuous depth and **global convergence shatters three different ways**—including a local trap that **no fixed diffusion temperature can erase**.
- **Key Results:**
  - **Positive-NTK softmax trap (Thm. 3):** Just two unequal-mass tokens create a `W_∞`-open basin of smooth densities with strictly positive initial NTK collapsing to positive risk despite a reachable zero-risk target.
  - **No smooth headwise convexification (Thm. 5 & Cor. 6):** A 3D resonant `2π` rotation hits a suboptimal saddle and provably blocks *any* smooth invertible headwise reparameterization from convexifying the landscape.
  - **Diffusion-proof `W₂` local minimum (Thm. 7):** Small weight decay yields a strict nonglobal Wasserstein local minimum surviving **every** fixed diffusion level `β ≥ 0`.
  - **Exact recovery map (Props. 8 & 10, Thm. 9):** Global convergence returns under monotone scalar readout or dominating weight-decay curvature.
- **Proof Weapon:** Quadratic active-softmax cancellation + exact mean / Ornstein–Uhlenbeck free-energy decoupling + accumulated directional kernel scaling.

---

## Quick Verification (Lean 4)

Install [elan](https://lean-lang.org/lean4/doc/quickstart.html), Git, and Python 3.10+, then run from the repo root:

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

Pass `--offline` after the first cached run. The script reassembles the 4-chunk LRAT certificate byte-for-byte with SHA-256 checks, builds the main project + A.4 verification, checks all frozen hashes, and prints axioms for all 51 public statements. On low-RAM machines, set `LEAN_NUM_THREADS=2`.

## Repository Navigation

| Location | Contents |
| --- | --- |
| [`papers/`](papers/) | All 7 preprint PDFs (Papers 1–7) |
| [`PublicInterface/`](PublicInterface/) | 2 short Lean 4 entry points (51 exported statements) |
| [`LeanPapers/`](LeanPapers/) | Frozen main Lean 4 sources & finite certificates |
| [`verification/`](verification/) | Standalone A.4 ZFC-independence proof (pinned Flypitch) |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | One-command verifiers, frozen hashes, and README figures |

## Citation & Licensing

Cite the archive via [CITATION.cff](CITATION.cff), or cite individual preprints + theorem numbers with the repository version. Code & Lean proofs: [MIT](LICENSE) · Docs & preprints: CC BY 4.0 · Pinned Flypitch: Apache-2.0 ([LICENSES/README.md](LICENSES/README.md)).
