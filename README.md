# Dipolar Regularization of Classical Indeterminacies and Singularities
### *Split-Complex ($`j^2 = 1`$) Algebra, Sokhotski–Plemelj Resolvents, Cauchy–Riemann Harmonicity, and Clifford Torus $`\mathbb{T}^2 \subset S^3`$ Compactification — Machine-Verified in Lean 4*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24639841.svg)](https://doi.org/10.5281/zenodo.24639841)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue.svg)](lean_project/)
[![Modules Verified](https://img.shields.io/badge/Modules-16%20Verified%20(0%20sorry)-brightgreen.svg)](lean_project/DipolarSingularities.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-informational.svg)](lean_project/DipolarSingularities.lean)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--6194--1845-a6ce39.svg)](https://orcid.org/0009-0005-6194-1845)

**Artifact Type:** Preprint & Machine-Verified Lean 4 Software Library (not peer-reviewed)  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`16` unconditional modules, `7,198` Lake jobs passed, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`)  
**Series:** Dipolar Geometry

> [!NOTE]
> **Formal Scope & Classical Attribution:**
> - **Verified in Lean 4 (`16` modules, `7,198` Lake jobs, `0 sorry`):** Exact analytic regularizations of 26 classical singularities and resolvents, the algebraic obstruction `zero_mul_inv_cannot_equal_one` ($`\forall\,y\in\mathbb{R},\; 0\cdot y \ne 1`$), the **arbitrary-order $`m`$-th Neumann–Tikhonov hyper-dipolar resolvent hierarchy** (`hyperDipolarInv m eps`, $`\forall\,m\in\mathbb{N}`$: exact telescopic unity $`x\,s_{m,\varepsilon}(x) + r_\varepsilon(x)^m = 1`$, $`2m`$-th order super-algebraic convergence $`0 \le 1 - x\,s_{m,\varepsilon}(x) \le (\varepsilon/\vert x\vert)^{2m}`$, and exact origin stiffness quantization $`s'_{m,\varepsilon}(0) = m/\varepsilon^2`$) paired with the **universal regularizer accuracy–stiffness uncertainty theorem** (`universal_regularizer_accuracy_stiffness_uncertainty` for *every* $`f : \mathbb{R} \to \mathbb{R}`$: $`L \ge (1-\delta)/x^2`$), **all-order $`n`$-th Tikhonov spectral conservation** $`(x\,\mathrm{inv}_\varepsilon(x) + r_\varepsilon(x))^n = 1`$ ($`\forall\,n\in\mathbb{N}`$), **complete differential–integral Lebesgue calculus** (`∫_{a..b} inv_ε = dipolarLog_ε(b) - dipolarLog_ε(a)`, exact symmetric principal-value neutrality `∫_{-R..R} inv_ε = 0`, Wigner phase integral `∫_{-R..R} ε/(t²+ε²) = 2 arctan(R/ε)`, `HasDerivAt` 2nd-derivative curvature, and 3rd-order jerk quartic), complex Sokhotski–Plemelj resolvents, 2D Cauchy–Riemann harmonicity ($`\Delta_{2\mathrm{D}} = 0`$), Herglotz positivity, Cayley $`S`$-matrix unitarity ($`\vert S\vert^2 = 1`$), and Clifford Torus $`\mathbb{T}^2 \subset S^3`$ compactification, strictly under canonical axioms `[propext, Classical.choice, Quot.sound]`.
> - **Scope of Physical Pole Profiles (`Module 14`):** In `DiracDeltaSchwarzschildAndZetaPole.lean`, the radial factor $`r \cdot s_\varepsilon(r - r_s)`$ and simple-pole profile $`s_\varepsilon(s - 1)`$ formalize **local 1D scalar pole-factor regularizations** alongside the standard Lorentzian nascent delta kernel; they do **not** formalize the Einstein field equations, geodesic completeness in general relativity, or the global analytic continuation of Riemann's $`\zeta(s)`$.
> - **Classical Foundations & Applied Output:** Identifies $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2} = \Re\bigl(\frac{1}{x+i\varepsilon}\bigr)`$ explicitly as the classical Cauchy resolvent real part / rank-1 Tikhonov pseudoinverse (Tikhonov 1943), pairing the 16-module Lean 4 archive with **branchless GPU / 3D / ML shader primitives** (`shaders/dipolar_branchless_math.glsl`) benchmarked across 200,013 edge-case inputs (`0` `NaN`/`Inf` faults, `0.000e+00` odd-symmetry error).

---

## 1. Geometric & Algebraic Proposal: Regularizing Classical Indeterminacies

In flat affine arithmetic, singularities such as $`1/0`$, $`0/0`$, $`\infty - \infty`$, or $`0^0`$ act as terminal crashes (`NaN`/`Inf` in IEEE-754) that destroy all directional and phase information. Under **angular dipolar phase geometry**, each singularity unfolds into a smooth, conservation-preserving fiber:

- **Compact Geometric Carrier ($`S^1`$ & $`\mathbb{T}^2 \subset S^3`$):** Stereographic projection $`x \mapsto \left(\frac{1-x^2}{1+x^2}, \frac{2x}{1+x^2}\right) \in S^1`$ turns $`x \mapsto 1/x`$ into exact vertical reflection with $`\pm\infty`$ at the smooth North Pole $`(-1, 0)`$, while pairs $`(x, y) \in \mathbb{R}^2`$ compactify onto the unit Clifford Torus $`\mathbb{T}^2 \subset S^3`$.
- **Split-Complex Null-Cone Algebra ($`j^2 = 1`$):** Every $`z = a + b j \in \mathbb{D} = \mathbb{R}[j]/(j^2 - 1)`$ decomposes orthogonally onto null-cone idempotents $`z = (a+b)e_+ + (a-b)e_-`$ ($`e_+ e_- = 0`$).
- **Exact Tikhonov Spectral Conservation:** The dipolar inverse $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2 + \varepsilon^2}`$ obeys:
  <br>$`\displaystyle x \cdot \mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2 + \varepsilon^2} = 1, \qquad \left\vert \mathrm{inv}_\varepsilon(x) \right\vert \le \frac{1}{2\varepsilon}, \qquad \lim_{\varepsilon \to 0^+} \mathrm{inv}_\varepsilon(x) = \frac{1}{x} \;\; (x \ne 0).`$
- **Analytic Closure — Sokhotski–Plemelj, Cauchy–Riemann & Cayley Unitarity (`Modules 15 & 16`):**
  <br>$`\displaystyle \frac{1}{x \mp i\varepsilon} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2 + \varepsilon^2}, \qquad \frac{d}{dx}\mathrm{dipolarLog}_\varepsilon(x) = \mathrm{inv}_\varepsilon(x), \qquad \frac{d}{dx}\arctan\left(\frac{x}{\varepsilon}\right) = \frac{\varepsilon}{x^2+\varepsilon^2}, \qquad \left\vert\frac{x - i\varepsilon}{x + i\varepsilon}\right\vert^2 = 1.`$

---

## 2. Visual & Dynamical Evidence (4 Vector SVGs + 3 Live Animations)

### Animation 1: Live $`\varepsilon`$-Sweep of $`1/0`$ Dipolar & Order-2 Hyper-Dipolar Regularization + Exact Tikhonov Conservation
*Left: classical $`1/x`$ blow-up (red dashed) vs. Dipolar $`s_{1,\varepsilon}(x)`$ (cyan, bounded by $`\pm 1/(2\varepsilon)`$) and Order-2 Hyper-Dipolar $`s_{2,\varepsilon}(x)`$ (purple, sharp optimal peak $`\pm C_2^*/\varepsilon`$ with $`C_2^{*2} = (107+51\sqrt{17})/512`$). Right: exact Tikhonov spectral energy partition $`x\cdot\mathrm{inv}_\varepsilon(x) + \varepsilon^2/(x^2+\varepsilon^2) \equiv 1.000000`$.*
<p align="center">
  <img src="figures/animations/01_dipolar_1_over_0_sweep.gif" alt="Dipolar 1/0 Sweep Animation" width="100%" />
</p>

### Animation 2: Live $`\varepsilon`$-Sweep of $`\ln(0)`$ Potential and $`\tan(\pi/2)`$ Asymptote Resolution
*Left: classical $`\ln\vert x\vert \to -\infty`$ (red dashed) vs. smooth Dipolar Log $`\frac{1}{2}\ln(x^2+\varepsilon^2) \ge \ln\varepsilon`$ (cyan, gold finite floor, Lebesgue FTC-2 potential). Right: classical $`\tan\theta \to \pm\infty`$ vs. smooth Dipolar Tan (exact $`0`$ at $`\pi/2`$, bounded by $`\frac{1}{2\varepsilon}`$).*
<p align="center">
  <img src="figures/animations/02_ln0_and_tan_asymptote_sweep.gif" alt="Dipolar ln(0) and tan(pi/2) Sweep Animation" width="100%" />
</p>

### Animation 3: Sokhotski–Plemelj Causal Propagator & Unitary Cayley $`S`$-Matrix ($`\vert S_\varepsilon\vert^2 = 1`$)
*Left: real Cauchy Principal Value $`\mathrm{inv}_\varepsilon(x)`$ (cyan) and imaginary Lorentzian Dirac kernel $`\frac{\varepsilon}{x^2+\varepsilon^2}`$ (gold). Right: unitary Cayley scattering trajectory $`S_\varepsilon(x) = \frac{x-i\varepsilon}{x+i\varepsilon}`$ winding smoothly around the unit circle $`S^1`$ ($`\vert S_\varepsilon(x)\vert^2 = 1.000000`$).*
<p align="center">
  <img src="figures/animations/03_sokhotski_plemelj_resolvent_sweep.gif" alt="Sokhotski-Plemelj Complex Resolvent Animation" width="100%" />
</p>

![Figure 1: Classical Blow-Ups (1/0, ln 0) vs. Dipolar Regularizations](figures/fig1_division_and_log_regularization.svg)

![Figure 2: Resolution of 0/0, 0·∞, and Dual 0^0 ↔ ∞^0 Phase Fibers](figures/fig2_zero_over_zero_and_power_fibers.svg)

![Figure 3: Split-Complex Null Cone (j²=1), Clifford Torus T² & UV Phase Cutoff](figures/fig3_clifford_torus_and_uv_cutoff.svg)

![Figure 4: Sokhotski–Plemelj Complex Resolvent & Branchless GPU Shader Comparison](figures/fig4_sokhotski_plemelj_and_gpu.svg)

---

## 3. GPU, Gaming, Real-Time 3D & ML Compute Applications (Zero Warp Divergence, Zero `NaN`)

Branchless reciprocal stability is a universal GPU hardware advantage across **game engines & real-time 3D graphics** (Vulkan, DirectX 12, WebGPU, Unity, Unreal: Cook–Torrance GGX PBR specular denominators `4 * NdotV * NdotL`, grazing-angle firefly elimination, tangent-space Gram–Schmidt normalization, inverse-square lights, ray-marching SDF gradients, skeletal IK & cloth physics) as well as **GPU scientific compute & ML kernels** (CUDA, HIP, Triton: LayerNorm/RMSNorm/Adam denominators, $`N`$-body gravitational softening, SPH fluid kernels).

Comparison of `dipolarInv` with standard shader workarounds:
- **Naive `1.0 / x`:** emits `NaN`/`Inf` pixel fireflies that propagate across post-processing bloom/TAA passes.
- **Conditional `if (abs(x) < 1e-6)`:** induces SIMD warp/wavefront branch divergence across 32/64 GPU threads.
- **Asymmetric `1.0 / max(x, 1e-4)`:** breaks odd sign symmetry (`inv(-x) != -inv(x)`), creating specular seams across sign flips at grazing angles.
- **Certified `dipolarInv(x, eps) = x / (x*x + eps*eps)`:** **0 `if` branches**, **0 `NaN`/`Inf`**, **exact odd symmetry**, and Lean 4–certified amplitude ceiling $`\frac{1}{2\varepsilon}`$.

Full drop-in GLSL / HLSL / WGSL / CUDA header: [`shaders/dipolar_branchless_math.glsl`](shaders/dipolar_branchless_math.glsl)

```glsl
// Lean 4-certified branchless GPU primitives (zero `if` branches, zero NaN/Inf, exact odd symmetry)
float dipolarInv(float x, float eps)     { return x / (x * x + eps * eps); }          // |.| <= 1/(2*eps)
float dipolarRotor(float psi, float eps) { return psi / (psi + eps); }                // 0/0 -> [0, 1)
vec3  dipolarNormalize(vec3 v, float e)  { return v * inversesqrt(dot(v, v) + e*e); } // safe at v = 0

// Real-Time 3D / Gaming Cook-Torrance GGX PBR Specular (replaces `/` or asymmetric `max(denom, 1e-4)`)
float dipolarPBRSpecular(float D, float F, float G, float NdotV, float NdotL, float eps) {
    return (D * F * G) * dipolarInv(4.0 * NdotV * NdotL, eps);
}
```

### Empirical Stress Benchmark (`scripts/benchmark_gpu_branchless_vs_naive.py`, 200,013 edge-case inputs)

| Metric (zeros, subnormals, grazing $`\pm 10^{-8}`$, bulk grid) | Naive `1/x` | Clamp `1/max(x, ε)` | **Branchless `dipolarInv`** |
| :--- | :---: | :---: | :---: |
| `ZeroDivision` / `NaN` / `Inf` faults | `3` | `0` | **`0`** |
| Odd-symmetry violations $`\vert\mathrm{inv}(-x)+\mathrm{inv}(x)\vert > 10^{-9}`$ | — | `200,013` | **`0` (`0.000e+00`)** |
| Max amplitude ratio $`\vert\mathrm{inv}(x)\vert / (1/2\varepsilon)`$ | `∞` | `2.000` | **`1.000000` (certified $`\le 1`$)** |
| Max Tikhonov conservation / Cayley $`\vert S\vert^2 - 1`$ residual | — | — | **`3.33e-16` / `6.66e-16`** |

---

## 4. Complete Resolution Table — Angular & Dipolar Phase Geometry (26 Forms & Theorems, 16 Modules)

| Classical Form / Theorem | Angular / Dipolar Phase Resolution & Exact Conservation Law | Mod. |
| :--- | :--- | :-: |
| **Null Cone ($`j^2 = 1`$)** | Orthogonal null-cone idempotents $`z = (a+b)e_+ + (a-b)e_-`$, multiplicative norm $`N(zw)=N(z)N(w)`$, exact inverse off $`a=\pm b`$ | 1 |
| **$`1 / 0`$ (Pole)** | Dipolar inverse $`\mathrm{inv}_\varepsilon(x)=\frac{x}{x^2+\varepsilon^2}`$ ($`0\mapsto 0`$, $`\vert\cdot\vert \le \frac{1}{2\varepsilon}`$, $`\to 1/x`$) & stereographic $`S^1`$ reflection | 2 |
| **$`0 / 0`$ (Hole)** | Phase rotor $`\frac{\psi}{\psi+\varepsilon}\in[0,1) \to \mathbf{1}_{\psi>0}`$ & angular ray fiber $`\frac{r\sin\theta}{r\cos\theta} = \tan\theta \in \mathbb{RP}^1 \cong S^1`$ | 3 |
| **$`\infty - \infty`$** | Exact odd cancellation $`\mathrm{inv}_\varepsilon(x)+\mathrm{inv}_\varepsilon(-x)=0`$ & discrete past–future zero-sum neutrality | 4 |
| **$`0 \cdot \infty`$ & Slope** | Bounded balance $`x\,\mathrm{inv}_\varepsilon(x)=\frac{x^2}{x^2+\varepsilon^2}\in[0,1)\to 1`$ & exact negative phase derivative $`\frac{d}{dx}\arctan\frac{p-x}{x}`$ | 5 |
| **$`0^0`$, $`\infty^0`$, $`1^\infty`$** | Smooth $`(x^2+\varepsilon^2)^{y/2}`$ ($`=1`$ at $`y=0`$), dual log-fiber $`x^{c/\ln x}=(1/x)^{c/\ln(1/x)}=e^c`$, geodesic $`(e^{a/n})^n=e^a`$ | 6 |
| **$`\ln(0)`$ & UV Tail** | Dipolar log $`\frac{1}{2}\ln(x^2+\varepsilon^2) \ge \ln\varepsilon \to \ln\vert x\vert`$ & sharp UV phase ceiling $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$ | 7 |
| **Global $`\mathbb{R}^2`$ Lift** | Exact compactification onto the flat Clifford Torus $`\mathbb{R}^2 \to \mathbb{T}^2 \subset S^3`$ with unit norm $`\equiv 1`$ | 8 |
| **$`\tan(\pi/2)`$ & $`\sin x/x`$** | Bounded $`\mathrm{dipolarTan}_\varepsilon(\pi/2)=0`$ ($`\le \frac{1}{2\varepsilon}`$) & global sinc bound $`\vert\mathrm{dipolarSinc}_\varepsilon(x)\vert \le 1`$ | 9 |
| **Tikhonov & Coulomb $`1/r`$** | Exact spectral energy conservation $`x\,\mathrm{inv}_\varepsilon(x)+\frac{\varepsilon^2}{x^2+\varepsilon^2}=1`$ & $`0 < 1/\sqrt{r^2+\varepsilon^2} \le 1/\varepsilon`$ | 10 |
| **$`\cot 0`$, $`\sec`$, $`\csc`$, $`e^{1/x}`$** | Value $`0`$ at trig poles ($`\le\frac{1}{2\varepsilon}`$); essential $`\exp(\mathrm{inv}_\varepsilon(x))`$ confined to $`[e^{-1/(2\varepsilon)}, e^{1/(2\varepsilon)}]`$ | 11 |
| **$`\mathrm{csch}\,0`$ & No-Go** | Bounded $`\mathrm{dipolarCsch}_\varepsilon`$ ($`\le\frac{1}{2\varepsilon}`$) AND algebraic no-go proof that $`0 \cdot \mathrm{inv}_0 \ne 1`$ in $`\mathbb{R}`$ | 12 |
| **Order-`m` Hyper-Dipolar Hierarchy & Sharp `(107+51√17)/512` Constant (`∀ m : ℕ`)** | Telescopic $`x\,s_{m,\varepsilon}(x)+r_\varepsilon(x)^m=1`$, **sublinear $`\varepsilon^2 s_{m,\varepsilon}^2 \le (2m-1)/4 < m^2/4`$**, **exact sharp $`m=2`$ constant $`C_2^{*2} = (107+51\sqrt{17})/512`$ (`iff` $`x^2 = \frac{\sqrt{17}-3}{2}\varepsilon^2`$, attained!)**, $`s'_{m,\varepsilon}(0)=m/\varepsilon^2`$, & universal $`L \ge (1-\delta)/x^2`$ | 13 |
| **$`\delta(0)`$, $`r=r_s`$ Factor, $`(s-1)^{-1}`$ Factor, $`\frac{1}{2\sqrt{x}}`$** | Bounded Lorentzian $`\delta_\varepsilon`$, local 1D radial factor $`r\,s_\varepsilon(r-r_s)`$, local simple-pole profile $`s_\varepsilon(s-1)`$ & cusp derivative | 14 |
| **Sokhotski–Plemelj $`\frac{1}{x \mp i\varepsilon}`$** | Exact complex causal resolvent $`\frac{1}{x\mp i\varepsilon} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2+\varepsilon^2}`$, real-axis jump & Pythagorean modulus | 15 |
| **Cauchy–Riemann, Lebesgue Integrals & Jerk Hierarchy** | Exact FTC-2 integrals $`\int_a^b \mathrm{inv}_\varepsilon = \Delta\mathrm{dipolarLog}_\varepsilon`$, $`\int_{-R}^R \mathrm{inv}_\varepsilon = 0`$, $`\int_{-R}^R \frac{\varepsilon}{t^2+\varepsilon^2} = 2\arctan(R/\varepsilon)`$, all-order $`n\in\mathbb{N}`$ Tikhonov unity, `HasDerivAt` curvature, 2D harmonicity $`\Delta = 0`$ & Cayley unitarity $`\vert S\vert^2 = 1`$ | 16 |

---

## 5. Formal Verification Index (`16` Lean 4 Modules, `0 sorry`) & Reproducible Commands

- **Lean 4 Modules (`lean_project/DipolarSingularities/`):** `SplitComplexAndNullCone`, `DivisionByZeroAndProjectivePole`, `ZeroOverZeroAndPhaseRotor`, `InfinityMinusInfinityCancellation`, `ExponentialIndeterminaciesAndPhaseCurvature`, `PowerIndeterminaciesZeroZeroOneInf`, `LogarithmicSingularityAndUVCutoff`, `CliffordTorusLiftAndMasterSynthesis`, `TrigonometricPolesAndSincSingularity`, `MatrixInverseTikhonovAndDirectImplications`, `TranscendentalPolesAndEssentialExp`, `HyperbolicPolesAndUniversalityLimits`, `HigherOrderTikhonovAndDipolarDerivative`, `DiracDeltaSchwarzschildAndZetaPole`, `SokhotskiPlemeljAndResolventIdentity`, `CauchyRiemannHarmonicAndCayleyUnitarity`.
- **Hardened CI (`.github/workflows/lean_ci.yml`):** Full `lake build`, forbidden-token audit (`sorry|admit|axiom|native_decide|opaque|unsafe|constant|partial|@[extern`), **strict Python exact-whitelist `#print axioms` verification** (`<= {propext, Classical.choice, Quot.sound}`), numerical singularity suite, GPU stability benchmark, and SVG generation check.

```bash
# 1. Verify all 16 Lean 4 modules (7,198 Lake jobs, 0 sorry)
cd lean_project
lake exe cache get
lake build

# 2. Run numerical verifiers, GPU/3D/ML benchmark & regenerate all visuals
cd ..
python3 verify_dipolar_singularities.py
python3 scripts/benchmark_gpu_branchless_vs_naive.py
python3 scripts/generate_figures.py
python3 scripts/generate_extended_visuals.py
```

## 6. Core Geometric, Kinematic & GPU Series (`0 sorry` in Lean 4)

The exact same regularized Cauchy–Tikhonov pair $`(\mathrm{inv}_\varepsilon(x),\; \frac{\varepsilon}{x^2+\varepsilon^2})`$ serves as the 1D–2D analytic foundation for our core geometric, kinematic, and GPU compute repositories:
- **[`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)** *(Umbrella Monograph, Focused 3D/6DoF Kinematics Paper & Kernels)* — Inductive $`2^k`$-D Cayley–Dickson tower, variational uniqueness & $`k=2\to 3\to 4`$ phase-transition classification, **10 Lean 4 modules**, with CPU SIMD & Vulkan GPU benchmark protocol [`BENCHMARK_PROTOCOL.md`](https://github.com/airoman/dipolar-geometry/blob/main/docs/BENCHMARK_PROTOCOL.md).
- **[`dipolar-coquaternion-geometry`](https://github.com/airoman/dipolar-coquaternion-geometry)** — 4D $`\mathbb{H}(\mu)`$, zero-trig 3D IK (`1.31×` CPU) & skeletal skinning (`1.33×` CPU, `1.82×` dGPU / `1.98×` iGPU Vulkan, `16` Lean 4 modules).
- **[`dipolar-octonion-geometry`](https://github.com/airoman/dipolar-octonion-geometry)** — 8D–16D $`\mathbb{O}(\mu_1,\mu_2)`$, compact planetary 6DoF `SE(3)` (`2.47×` CPU, `1.45×` dGPU / `1.41×` iGPU Vulkan) & `O(8)` $`E_8`$ quantization (`5.24×` CPU, `11.95×` dGPU / `21.30×` iGPU Vulkan, `16` Lean 4 modules).
- **[`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders)** — Branchless GLSL/HLSL/WGSL/CUDA/Unity headers, WebGL2 playground, and cross-vendor `RTX 5060 Ti` dGPU + `AMD Radeon` iGPU Vulkan `1.4` compute benchmark.

<details>
<summary><b>Standalone Pure-Mathematics Formalization Appendices in Lean 4</b></summary>

For readers interested in pure operator-algebra, spectral moment, and analytic formalizations on $`\mathbb{T}^2 \subset S^3`$ (including single-mode Breit–Wigner / Cayley $`S`$-matrix unitarity from Modules 15–16):
- [`dipolar-past-future-algebra`](https://github.com/airoman/dipolar-past-future-algebra) (DOI [`10.5281/zenodo.24639811`](https://doi.org/10.5281/zenodo.24639811), `12` Lean 4 modules) · [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170), `42` modules) · [`double-slit-phase-geometry`](https://github.com/airoman/double-slit-phase-geometry) (DOI [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898), `9` Hilbert/phase modules).
</details>

---

## Manuscripts & Assets
- **English Edition:** [`PDF`](papers/DIPOLAR_REGULARIZATION_OF_CLASSICAL_SINGULARITIES.pdf) · [`Markdown`](papers/DIPOLAR_REGULARIZATION_OF_CLASSICAL_SINGULARITIES.md) · [`LaTeX (.tex)`](papers/DIPOLAR_REGULARIZATION_OF_CLASSICAL_SINGULARITIES.tex)
- **Spanish Edition:** [`PDF (ES)`](papers/REGULARIZACION_DIPOLAR_DE_SINGULARIDADES_CLASICAS_ES.pdf) · [`Markdown (ES)`](papers/REGULARIZACION_DIPOLAR_DE_SINGULARIDADES_CLASICAS_ES.md)
- **Branchless GPU Shader Header:** [`shaders/dipolar_branchless_math.glsl`](shaders/dipolar_branchless_math.glsl)
- **Citation & License:** [`CITATION.cff`](CITATION.cff) · [`LICENSE`](LICENSE) (Apache-2.0)
