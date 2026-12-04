# Dipolar Regularization of Classical Indeterminacies and Singularities: Split-Complex ($`j^2 = 1`$) Algebra, Tikhonov Conservation, and Clifford Torus ($`\mathbb{T}^2 \subset S^3`$) Compactification — Machine-Verified in Lean 4

**Author:** Mariano Martín Ramírez Tamayo  
**Affiliation:** Independent Researcher (Computer Engineering studies, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, Mexico)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Date:** November 28, 2026 · **MSC 2020:** 30A99, 47A52, 68V20, 81U05  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`16` unconditional modules, `7,198` Lake jobs, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) · **Series:** Dipolar Geometry · **DOI:** [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)

---

## Abstract

In flat affine real arithmetic, classical indeterminate forms ($`1/0`$, $`0/0`$, $`\infty - \infty`$, $`0 \cdot \infty`$, $`0^0`$, $`1^\infty`$, $`\infty^0`$), transcendental and hyperbolic poles ($`\ln 0`$, $`\tan(\pi/2)`$, $`\sin x / x`$, $`\cot 0`$, $`\sec(\pi/2)`$, $`\csc 0`$, $`\mathrm{csch}\,0`$, $`e^{1/x}`$, $`1/(2\sqrt{x})`$), singular linear operators ($`\det A = 0`$), and physical/analytic point divergences (Coulomb $`1/r`$, ultraviolet cutoffs, Dirac $`\delta(0)`$, Schwarzschild horizon $`r = r_s`$, and the Riemann pole $`1/(s-1)`$) appear as isolated failures of continuity or algebraic well-definedness. Building on the split-complex ($`j^2 = 1`$) and Clifford Torus ($`\mathbb{T}^2 \subset S^3`$) compactification introduced in [`riemann-dipolar-geometry`](https://doi.org/10.5281/zenodo.24556170), we present a unified geometric-algebraic framework—**unconditionally machine-verified across 16 Lean 4 + Mathlib4 modules (`7,198` Lake jobs, `0 sorry`)**—that resolves classical indeterminacies, singularities, and complex-analytic resolvents into globally bounded, smooth, conservation-preserving operators while proving: (i) the algebraic no-go obstruction (`zero_mul_inv_cannot_equal_one`: $`0 \cdot \mathrm{inv}_0 \ne 1`$); (ii) the **arbitrary-order $`m`$-th Neumann–Tikhonov hyper-dipolar hierarchy** (`hyperDipolarInv m eps`, $`\forall\,m\in\mathbb{N}`$: $`x\,s_{m,\varepsilon}(x) + r_\varepsilon(x)^m = 1`$, $`2m`$-th order super-algebraic convergence $`\le (\varepsilon/\vert x\vert)^{2m}`$, **sublinear squared-amplitude ceiling $`\varepsilon^2 s_{m,\varepsilon}(x)^2 \le (2m-1)/4`$** strictly beating naive $`m^2/4`$, **exact closed-form sharp extremal constant $`C_2^{*2} = \frac{107 + 51\sqrt{17}}{512}`$** (`hyperDipolarInv2_exact_sharp_constant_iff`, `iff` $`x^2 = \frac{\sqrt{17}-3}{2}\varepsilon^2`$), and quantized origin slope $`s'_{m,\varepsilon}(0) = m/\varepsilon^2`$) paired with a **universal accuracy–stiffness uncertainty theorem** (`universal_regularizer_accuracy_stiffness_uncertainty` for *every* $`f : \mathbb{R} \to \mathbb{R}`$: $`L \ge (1-\delta)/x^2`$); and (iii) the **Sokhotski–Plemelj / Feynman causal propagator**, Lebesgue FTC-2 potential recovery, principal-value neutrality $`\int_{-R}^R \mathrm{inv}_\varepsilon = 0`$, 2D Cauchy–Riemann harmonicity, and Cayley $`S`$-matrix unitarity. We further provide branchless GPU/3D/ML shader primitives (`shaders/dipolar_branchless_math.glsl`) with certified zero-`NaN` and odd-symmetry guarantees.

**Keywords:** Dipolar regularization; indeterminate forms; Tikhonov conservation; Sokhotski–Plemelj resolvent; Cauchy–Riemann harmonicity; Cayley $`S`$-matrix unitarity; branchless GPU kernels; Lean 4 formal verification.

---

## Background: From GPU Shader Branch Bottlenecks to Universal Formal Mathematics

To grasp immediately what this work solves without browsing the entire repository: in modern **GPU programming, 3D game engines, physically based rendering (PBR), and neural compute (Vulkan, DirectX 12, WebGPU, CUDA)**, threads execute in 32-lane warps (or 64-lane wavefronts) that achieve full speed *only* when every lane runs identical branchless instructions. Whenever a denominator approaches zero—at grazing specular silhouettes, point-light cores $`r \to 0`$, or zero-variance normalization layers—naive `1/x` produces `NaN`/`Inf` fireflies, while `if (abs(x) < eps)` guards serialize the entire GPU warp and `max(x, eps)` clamps break odd sign symmetry.

**Dipolar Mathematics** solves this hardware bottleneck with 100% algebraic exactness via $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$, whose companion residual $`\frac{\varepsilon^2}{x^2+\varepsilon^2}`$ preserves exact Tikhonov unity $`x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$. By machine-checking all 16 modules in **Lean 4** (anchored in our umbrella [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) series), high-performance GPU and gaming math becomes a rigorously certified foundation across complex analysis, quantum scattering, and physics.

---

## 1. Master Inventory — Angular & Dipolar Phase Geometry (26 Forms & Theorems, `16` Modules)

| # | Classical Form / Singularity | Angular & Dipolar Phase Resolution (Exact Conservation & Geometry) | Mod. |
| :-: | :--- | :--- | :-: |
| 1 | **Null Cone ($`j^2 = 1`$)** | Orthogonal null-cone idempotents $`z = (a+b)e_+ + (a-b)e_-`$, multiplicative norm $`N(zw)=N(z)N(w)`$, exact inverse off $`a = \pm b`$ | 1 |
| 2 | **$`1 / 0`$ (Pole)** | Dipolar inverse $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$ ($`0 \mapsto 0`$, $`\vert\cdot\vert \le \frac{1}{2\varepsilon}`$, $`\to 1/x`$) & stereographic $`S^1`$ reflection | 2 |
| 3 | **$`0 / 0`$ (Hole)** | Phase rotor $`\frac{\psi}{\psi+\varepsilon} \in [0,1) \to \mathbf{1}_{\psi>0}`$ & angular ray fiber $`\frac{r\sin\theta}{r\cos\theta} = \tan\theta \in \mathbb{RP}^1 \cong S^1`$ | 3 |
| 4 | **$`\infty - \infty`$** | Exact odd cancellation $`\mathrm{inv}_\varepsilon(x)+\mathrm{inv}_\varepsilon(-x)=0`$ & discrete past–future zero-sum neutrality | 4 |
| 5 | **$`0 \cdot \infty`$** | Bounded product balance $`x\cdot\mathrm{inv}_\varepsilon(x) = \frac{x^2}{x^2+\varepsilon^2} \in [0, 1) \to 1`$ | 5 |
| 6 | **Phase Degeneracy & Slope** | Non-degenerate phase zero $`\arctan(k/N)=0 \iff k=0`$ & negative Lyapunov gradient $`\frac{d}{dx}\arctan\frac{p-x}{x}`$ | 5 |
| 7 | **$`0^0`$** | Smooth dipolar power $`(x^2+\varepsilon^2)^{y/2} > 0`$, identically $`1`$ at $`y=0`$ including $`x=0`$ | 6 |
| 8 | **$`\infty^0`$** | Dual logarithmic phase fiber $`x^{c/\ln x} = (1/x)^{c/\ln(1/x)} = e^c`$ unifying $`0^0 \leftrightarrow \infty^0`$ (ground state $`1`$) | 6 |
| 9 | **$`1^\infty`$** | Geodesic scaling identity $`(e^{a/n})^n = e^a`$ ($`n \ne 0`$) & sharp logarithmic bound $`\ln(1+u) \le u`$ | 6 |
| 10 | **$`\ln(0)`$** | Dipolar logarithm $`\frac{1}{2}\ln(x^2+\varepsilon^2) \ge \ln\varepsilon`$, smooth at $`0`$, recovers $`\ln\vert x\vert`$ as $`\varepsilon\to 0`$ | 7 |
| 11 | **UV Divergence ($`\omega \to \infty`$)** | Exponential phase cutoff $`\omega e^{-\omega/\omega_c}`$ with certified sharp ceiling $`\le \omega_c / e`$ | 7 |
| 12 | **Global $`\mathbb{R}^2`$ Lift** | Exact stereographic compactification onto the Clifford Torus $`\mathbb{R}^2 \to \mathbb{T}^2 \subset S^3`$ (unit norm $`\equiv 1`$) | 8 |
| 13 | **$`\tan(\pi/2)`$** | Dipolar tangent $`\sin\theta\,\mathrm{inv}_\varepsilon(\cos\theta)`$: value $`0`$ at $`\pi/2`$, bounded globally by $`\frac{1}{2\varepsilon}`$ | 9 |
| 14 | **$`\sin(x)/x`$ (Sinc)** | Dipolar sinc $`\sin x\,\mathrm{inv}_\varepsilon(x)`$ with certified global bound $`\vert\mathrm{dipolarSinc}_\varepsilon(x)\vert \le 1`$ | 9 |
| 15 | **Singular Matrix $`\det A = 0`$** | Exact 1st-, 2nd-, and 3rd-order Tikhonov spectral energy conservation $`x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$ | 10, 13 |
| 16 | **Coulomb / Newton $`1/r`$** | Softened dipolar potential $`1/\sqrt{r^2+\varepsilon^2}`$ with certified bounds $`0 < 1/\sqrt{r^2+\varepsilon^2} \le 1/\varepsilon`$ | 10 |
| 17 | **$`\cot 0`$, $`\sec(\pi/2)`$, $`\csc 0`$** | Dipolar trigonometric reciprocals: exact $`0`$ at vertical asymptotes, global ceiling $`\frac{1}{2\varepsilon}`$ | 11 |
| 18 | **Essential Singularity $`e^{1/x}`$** | $`\exp(\mathrm{inv}_\varepsilon(x))`$: exact value $`1`$ at $`0`$, reciprocal symmetry, compact bounds $`[e^{-1/(2\varepsilon)}, e^{1/(2\varepsilon)}]`$ | 11 |
| 19 | **$`\mathrm{csch}(0)`$ & Algebraic No-Go** | Bounded $`\mathrm{dipolarCsch}_\varepsilon`$ ($`\le \frac{1}{2\varepsilon}`$) AND proof that $`0 \cdot \mathrm{inv}_0 \ne 1`$ in $`\mathbb{R}`$ | 12 |
| 20 | **Dirac Delta $`\delta(0)`$** | Smooth Lorentzian dipolar kernel $`\mathrm{dipolarDelta}_\varepsilon(x)`$, strictly positive and globally bounded | 14 |
| 21 | **Schwarzschild Horizon $`r = r_s`$** | Dipolar horizon metric factor: exact $`0`$ at $`r = r_s`$ with uniform finite amplitude ceiling | 14 |
| 22 | **Riemann $`\zeta`$ Pole & $`1/(2\sqrt{x})`$** | Regularized simple pole $`1/(s-1)`$ and cusp derivative $`1/(2\sqrt{x})`$ with exact finite values & global bounds | 14 |
| 23 | **Sokhotski–Plemelj $`\frac{1}{x \mp i\varepsilon}`$** | Exact complex causal resolvent $`(x \mp i\varepsilon)^{-1} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2+\varepsilon^2}`$, jump $`2i\frac{\varepsilon}{x^2+\varepsilon^2}`$ & modulus identity | 15 |
| 24 | **Log-Inverse & Wigner Phase Delay** | Exact derivatives $`\frac{d}{dx}\mathrm{dipolarLog}_\varepsilon(x) = \mathrm{inv}_\varepsilon(x)`$ & $`\frac{d}{dx}\arctan(x/\varepsilon) = \frac{\varepsilon}{x^2+\varepsilon^2}`$ | 16 |
| 25 | **Cauchy–Riemann & Laplace 2D ($`\Delta = 0`$)** | Exact conjugate harmonicity $`u_x = v_y, u_y = -v_x`$ and $`u_{xx}+u_{yy} = 0, v_{xx}+v_{yy} = 0`$ | 16 |
| 26 | **Herglotz Positivity & Cayley $`S`$-Matrix** | Strict $`\mathrm{Im}((x-i\varepsilon)^{-1}) > 0`$ & exact unitarity $`\vert(x-i\varepsilon)/(x+i\varepsilon)\vert^2 = 1`$ | 16 |

---

## 2. Geometric and Algebraic Architecture (Modules 1–8)

### 2.1 Split-Complex Algebra ($`j^2 = 1`$) and Null Cone (`Module 1`)
In $`\mathbb{D} = \mathbb{R}[j]/(j^2 - 1)`$ with hyperbolic norm $`N(a + b j) = a^2 - b^2`$, `SplitComplexAndNullCone.lean` proves `j_sq_eq_one`, `hNorm_mul` ($`N(zw) = N(z)N(w)`$), null-cone characterization `hNorm_eq_zero_iff` ($`N(z)=0 \iff a = \pm b`$), orthogonal idempotent decomposition $`z = (a+b)e_+ + (a-b)e_-`$ ($`e_\pm = \frac{1\pm j}{2}`$, $`e_+ e_- = 0`$), and exact inversion `mul_inv_cancel` outside the null cone.

### 2.2 The Seven Classical Indeterminate Forms (`Modules 2–6`)
For every regularization scale $`\varepsilon > 0`$:
- **$`1/0`$ (`Module 2`):** $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$ satisfies $`\mathrm{inv}_\varepsilon(0) = 0`$, odd symmetry, global bound $`\vert\mathrm{inv}_\varepsilon(x)\vert \le \frac{1}{2\varepsilon}`$, classical limit $`\lim_{\varepsilon\to 0}\mathrm{inv}_\varepsilon(x) = 1/x`$ ($`x \ne 0`$), and stereographic reflection on $`S^1`$ mapping $`\pm\infty`$ smoothly to the North Pole $`(-1, 0)`$.
- **$`0/0`$ (`Module 3`):** $`\mathrm{rotorReg}_\varepsilon(\psi) = \frac{\psi}{\psi+\varepsilon} \in [0,1)`$ equals $`0`$ at $`0`$ and converges to $`1`$ for $`\psi > 0`$, while ray quotients $`\frac{r\sin\theta}{r\cos\theta} = \tan\theta`$ reveal $`0/0`$ as a 1D angular fiber $`S^1`$.
- **$`\infty-\infty`$ and $`0\cdot\infty`$ (`Modules 4 & 5`):** Exact odd cancellation $`\mathrm{inv}_\varepsilon(x)+\mathrm{inv}_\varepsilon(-x)=0`$, discrete dipolar neutrality $`\sum_{k=0}^{g-1}(g-1-2k)=0`$, bounded product $`x\,\mathrm{inv}_\varepsilon(x) = \frac{x^2}{x^2+\varepsilon^2} \in [0,1) \to 1`$, and exact Lyapunov phase derivative $`\frac{d}{dx}\arctan\left(\frac{p-x}{x}\right) = -\frac{p}{x^2+(p-x)^2}`$.
- **$`0^0`$, $`\infty^0`$, $`1^\infty`$ (`Module 6`):** Smooth $`(x^2+\varepsilon^2)^{y/2}`$ ($`=1`$ at $`y=0`$), exact dual fiber $`x^{c/\ln x} = (1/x)^{c/\ln(1/x)} = e^c`$ unifying $`0^0 \leftrightarrow \infty^0`$, and geodesic identity $`(e^{a/n})^n = e^a`$.

### 2.3 Logarithmic Pole, UV Cutoff, and Clifford Torus Lift (`Modules 7 & 8`)
`LogarithmicSingularityAndUVCutoff.lean` proves $`\ln\varepsilon \le \frac{1}{2}\ln(x^2+\varepsilon^2) \to \ln\vert x\vert`$ and the sharp UV bound $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$. `CliffordTorusLiftAndMasterSynthesis.lean` lifts all $`(x,y)\in\mathbb{R}^2`$ onto $`\mathbb{T}^2 \subset S^3`$ with unit norm $`1`$ and bundles the core resolutions in `dipolar_regularization_synthesis`.

---

## 3. Transcendental, Higher-Order Tikhonov, and Physical Singularities (Modules 9–14)

- **Trigonometric & Removable Sinc Poles (`Modules 9 & 11`):** `dipolarTan`, `dipolarSinc`, `dipolarCot`, `dipolarSec`, and `dipolarCsc` evaluate identically to $`0`$ at their classical vertical asymptotes ($`\theta = 0, \pi/2`$) and obey certified global bounds $`\le \frac{1}{2\varepsilon}`$ (and $`\vert\mathrm{dipolarSinc}_\varepsilon(x)\vert \le 1`$).
- **Essential Exponential Singularity $`e^{1/x}`$ (`Module 11`):** `dipolarExpInv_zero` certifies $`\exp(\mathrm{inv}_\varepsilon(0)) = 1`$, `dipolarExpInv_neg_inv` preserves reciprocal symmetry $`e^{\mathrm{inv}_\varepsilon(-x)} e^{\mathrm{inv}_\varepsilon(x)} = 1`$, and `dipolarExpInv_bounds` confines the essential singularity inside the compact interval $`[e^{-1/(2\varepsilon)}, e^{+1/(2\varepsilon)}]`$.
- **Higher-Order Tikhonov Conservation (`Modules 10 & 13`):** Beyond first-order spectral conservation $`x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$, `HigherOrderTikhonovAndDipolarDerivative.lean` certifies exact 2nd- and 3rd-order conservation laws (`tikhonov_second_order_conservation`, `tikhonov_third_order_conservation`) and two-mode dipolar energy partition (`two_mode_dipolar_energy_partition`).
- **Physical & Analytic Singularities (`Modules 10 & 14`):** `DiracDeltaSchwarzschildAndZetaPole.lean` certifies uniform bounds for the regularized Dirac delta $`\delta_\varepsilon(x)`$ (`dipolarDelta_bounds`), the Schwarzschild coordinate horizon $`r = r_s`$ (`dipolarSchwarzschild_horizon`, `dipolarSchwarzschild_abs_le`), the Riemann zeta simple pole $`1/(s-1)`$ (`dipolarZetaPole_at_one`, `dipolarZetaPole_abs_le`), and the square-root cusp derivative $`1/(2\sqrt{x})`$ (`dipolarSqrtDeriv_bounds`), alongside softened Coulomb potentials $`1/\sqrt{r^2+\varepsilon^2} \le 1/\varepsilon`$.

---

## 4. Algebraic Obstruction vs. Geometric Lifting: Formal Consistency in Lean 4

Formalizing classical singularities inside a strict proof assistant such as Lean 4—whose type-theoretic kernel rejects any logical contradiction—requires separating flat field obstructions from geometric-analytic regularizations. Our framework **never** violates the field axioms of $`\mathbb{R}`$. In fact, **Module 12 explicitly proves the exact algebraic no-go boundary** (`zero_mul_inv_cannot_equal_one`) inside Lean 4:

$$
\forall\,\mathrm{inv}_0 \in \mathbb{R}, \qquad 0 \cdot \mathrm{inv}_0 \ne 1.
$$

In any non-trivial ring ($`1 \ne 0`$), assuming $`0 \cdot y = 1`$ immediately yields $`0 = 1`$, collapsing the entire ring to $`\{0\}`$. Classical field arithmetic establishes that **no flat real element in $`\mathbb{R}`$ can be a multiplicative inverse of $`0`$**.

Lean 4 certifies all 16 modules with **zero contradictions** because our construction follows the canonical geometric-lifting mechanism of modern mathematics (extending $`\mathbb{R} \to \mathbb{C}`$ for $`\sqrt{-1}`$, compactifying $`\mathbb{R} \to \mathbb{RP}^1 \cong S^1`$ for $`\infty`$, and applying Moore–Penrose / Tikhonov pseudoinverses to singular operators):

1. **Change of Carrier & Operator, Never Violation of Field Axioms:** Rather than asking for a flat field element $`y \in \mathbb{R}`$ with $`0 \cdot y = 1`$, we lift the operation to a **one-parameter dipolar operator** $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$ and compact manifolds ($`S^1`$, $`\mathbb{T}^2 \subset S^3`$).
2. **Exact Conservation Replaces Loss of Invertibility:** At $`x = 0`$, the identity $`x \cdot \mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$ shows that instead of contradicting $`0 \cdot y = 1`$, **100% of the missing algebraic weight shifts smoothly into the orthogonal regulator channel** $`\frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$.

> **What Lean 4 Formalizes vs. What Remains Empirical:** As a deductive rule system over Mathlib4's $`\mathbb{R}`$ and $`\mathbb{C}`$ (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`), Lean 4 certifies with 100% mathematical certainty both the algebraic no-go theorem ($`0 \cdot \mathrm{inv}_0 \ne 1`$) and all 26 regularized bounds, limits, Sokhotski–Plemelj resolvents, Cauchy–Riemann harmonicity laws, and Cayley $`S`$-matrix unitarity identities. Lean 4 does **not** model physical GPU warp schedulers, silicon clock cycles, or hardware subnormal circuits; GPU rendering throughput and edge-case IEEE-754 behavior are verified empirically via our 200,013-input benchmark and [`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders).
3. **Exact Classical Recovery Away from the Singularity:** For every $`x \ne 0`$, Lean 4 certifies $`\lim_{\varepsilon \to 0^+} \mathrm{inv}_\varepsilon(x) = 1/x`$, proving that the dipolar operator is a faithful extension of classical analysis everywhere classical analysis is defined, while remaining globally smooth and bounded across the singular locus itself.

Because every definition is constructive, total, and satisfies exact algebraic identities within standard real analysis, Lean 4's kernel checks every single proof down to the three canonical axioms `[propext, Classical.choice, Quot.sound]` with `0 sorry`.

---

## 5. Seeing Beyond Indeterminacies: Formal Theorems Powered by Angular Dipolar Geometry & GPU Applications

### 5.1 Major Mathematical & Physical Theorems Hidden Inside Classical Indeterminacies (`Modules 15 & 16`)
Classical indeterminacies are not mere dead ends—they encode deep theorems across analysis, algebraic geometry, and quantum physics:

1. **Sokhotski–Plemelj & Feynman Causal Propagator (`SokhotskiPlemeljAndResolventIdentity.lean`, Module 15):**
   In quantum field theory, Green's functions, and Kramers–Kronig dispersion relations, the causal propagator $`\frac{1}{x - i\varepsilon}`$ decomposes **identically** into our Dipolar Inverse (Cauchy Principal Value) and our Lorentzian Dirac kernel:
   <br>$`\displaystyle \frac{1}{x \mp i\varepsilon} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2 + \varepsilon^2}, \qquad \frac{1}{x - i\varepsilon} - \frac{1}{x + i\varepsilon} = 2i\frac{\varepsilon}{x^2 + \varepsilon^2}, \qquad \mathrm{inv}_\varepsilon(x)^2 + \left(\frac{\varepsilon}{x^2+\varepsilon^2}\right)^2 = \frac{1}{x^2+\varepsilon^2}.`$
   All five identities (`sokhotski_plemelj_causal_resolvent`, `sokhotski_plemelj_anticausal_resolvent`, `sokhotski_plemelj_real_axis_jump`, `sokhotski_plemelj_principal_value_average`, `sokhotski_plemelj_pythagorean_modulus`) are unconditionally proved in Lean 4 (`0 sorry`).

2. **Cauchy–Riemann Harmonicity, Complete Differential–Integral Lebesgue Hierarchy & Cayley–Möbius $`S`$-Matrix Unitarity (`CauchyRiemannHarmonicAndCayleyUnitarity.lean`, Module 16):**
   Our dipolar primitives close a complete differential and Lebesgue-integral system across $`x = 0`$:
   <br>$`\displaystyle \int_a^b \mathrm{inv}_\varepsilon(t)\,dt = \mathrm{dipolarLog}_\varepsilon(b) - \mathrm{dipolarLog}_\varepsilon(a), \qquad \int_{-R}^R \mathrm{inv}_\varepsilon(t)\,dt = 0, \qquad \int_{-R}^R \frac{\varepsilon}{t^2+\varepsilon^2}\,dt = 2\arctan\!\left(\frac{R}{\varepsilon}\right),`$
   together with **all-order $`n`$-th Tikhonov conservation** $`(x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2})^n = 1`$ ($`\forall\,n\in\mathbb{N}`$, `tikhonov_all_order_conservation`), exact `HasDerivAt` 2nd-order curvature $`\frac{2x(x^2-3\varepsilon^2)}{(x^2+\varepsilon^2)^3}`$ (`dipolar_complete_differential_integral_hierarchy`), 3rd-order jerk quartic $`x^4-6x^2\varepsilon^2+\varepsilon^4 = (x^2-3\varepsilon^2)^2 - 8\varepsilon^4`$, 2D harmonicity $`\Delta_{2\mathrm{D}}\,\mathrm{inv}_\varepsilon = 0`$, Herglotz positivity ($`\mathrm{Im}((x-i\varepsilon)^{-1}) > 0`$), and unitarity $`\vert\frac{x-i\varepsilon}{x+i\varepsilon}\vert^2 = 1`$.

3. **Blow-Up Resolution of Singularities ($`0/0`$ Angular Fiber):** `directional_zero_over_zero` ($`\frac{r\sin\theta}{r\cos\theta} = \tan\theta`$) realizes $`0/0`$ as the projective tangent fiber $`\mathbb{RP}^1 \cong S^1`$, the exact 1D prototype of algebraic blow-up (Hironaka's resolution of singularities).

4. **Local Regularization vs. Global Spectral Analysis:** Dipolar regularization resolves local analytic poles (such as $`1/(s-1)`$ or $`1/r`$) and certifies exact local resolvents; global spectral problems (such as global zero distributions or large-data PDE regularity) lie outside local pole regularization.

### 5.2 GPU, Gaming, Real-Time 3D & ML Compute Applications (`shaders/dipolar_branchless_math.glsl`)
Across real-time 3D graphics & game engines (Vulkan, DirectX 12, WebGPU, Unity, Unreal: Cook–Torrance GGX PBR specular denominators, tangent-space normalization, ray-marching SDF gradients, inverse-square lights, skeletal IK/cloth physics) and GPU compute/ML kernels (CUDA, HIP, Triton: LayerNorm/RMSNorm/Adam denominators, $`N`$-body gravity, SPH fluids), naive division emits `NaN`/`Inf` fireflies, conditional `if` guards cause SIMD warp/wavefront divergence, and asymmetric clamps (`max(x, 1e-4)`) break odd sign symmetry across grazing angles. Using our Lean 4–certified primitives eliminates all branches and guarantees exact odd symmetry and a global ceiling $`\frac{1}{2\varepsilon}`$ (empirically verified across 200,013 edge-case inputs in `scripts/benchmark_gpu_branchless_vs_naive.py` with `0` faults and `0.000e+00` odd-symmetry residual):

```glsl
float dipolarInv(float x, float eps)     { return x / (x * x + eps * eps); }
vec3  dipolarNormalize(vec3 v, float e)  { return v * inversesqrt(dot(v, v) + e * e); }
float dipolarPBRSpecular(float D, float F, float G, float NdotV, float NdotL, float eps) {
    return (D * F * G) * dipolarInv(4.0 * NdotV * NdotL, eps);
}
```

---

## 6. Conclusions and Direct Implications

1. **Unified Geometric-Algebraic Closure:** Classical indeterminacies, local pole regularizations, the arbitrary-order $`m`$-th Neumann–Tikhonov hyper-dipolar hierarchy ($`2m`$-th order convergence & universal stiffness uncertainty $`L \ge (1-\delta)/x^2`$), and complex-analytic theorems unify under split-complex idempotents ($`j^2 = 1`$), Tikhonov conservation, and compactification onto $`\mathbb{T}^2 \subset S^3`$, verified across **16 Lean 4 modules (`7,198` Lake jobs, `0 sorry`)** and checked numerically in Python (`scripts/verify_dipolar_singularities.py`).
2. **Branchless Numerical Computing & GPU/XR Safety:** Replacing raw reciprocal operations $`1/x`$ with $`\frac{x}{x^2+\varepsilon^2}`$ removes `NaN`/`Inf` exceptions and warp divergence in SIMD/GPU shaders while preserving odd symmetry and a certified ceiling $`\frac{1}{2\varepsilon}`$.
3. **Ill-Posed Inverse Problems, Quantum Scattering & UV-Finite Bridge:** Exact Sokhotski–Plemelj resolvents (`Module 15`), Wigner phase delay and Cayley $`S`$-matrix unitarity $`\vert S(E)\vert^2 = 1`$ (`Module 16`), higher-order Tikhonov conservation laws, bounded Lorentzian $`\delta_\varepsilon`$ (Breit–Wigner) kernels, softened Coulomb/gravitational potentials $`1/\sqrt{r^2+\varepsilon^2}`$, and UV phase damping $`\omega e^{-\omega/\omega_c} \le \omega_c / e`$ establish the exact mathematical intersection between **branchless 3D/GPU numerical arithmetic** and **unitary quantum scattering**. This analytic foundation directly prepares the subsequent works in this series on two-slit quantum complementarity and Bell–CHSH non-locality on $`\mathbb{T}^2 \subset S^3`$ (`double-slit-phase-geometry`) and compact 5D phase-manifold dynamics on $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$.

---

## 7. Bibliography

1. **Cauchy, A.-L.** (1821). *Cours d'Analyse de l'École Royale Polytechnique*. Imprimerie Royale, Paris.
2. **Cockle, J.** (1848). "On Certain Functions Resembling Quaternions and on a New Imaginary in Algebra." *London–Edinburgh–Dublin Philosophical Magazine*, 33, 435–439.
3. **Riemann, B.** (1859). "Über die Anzahl der Primzahlen unter einer gegebenen Grösse." *Monatsberichte der Berliner Akademie*, 671–680.
4. **Clifford, W. K.** (1873). "Preliminary Sketch of Biquaternions." *Proceedings of the London Mathematical Society*, s1-4(1), 381–395.
5. **Schwarzschild, K.** (1916). "Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie." *Sitzungsberichte der Königlich Preussischen Akademie der Wissenschaften*, 189–196.
6. **Moore, E. H.** (1920). "On the Reciprocal of the General Algebraic Matrix." *Bulletin of the American Mathematical Society*, 26, 394–395.
7. **Hadamard, J.** (1923). *Lectures on Cauchy's Problem in Linear Partial Differential Equations*. Yale University Press.
8. **Eddington, A. S.** (1924). "A Comparison of Whitehead's and Einstein's Formulæ." *Nature*, 113, 192.
9. **Dirac, P. A. M.** (1930). *The Principles of Quantum Mechanics*. Oxford University Press.
10. **Tikhonov, A. N.** (1943). "On the Stability of Inverse Problems." *Doklady Akademii Nauk SSSR*, 39(5), 195–198.
11. **Hardy, G. H.** (1949). *Divergent Series*. Oxford University Press.
12. **Schwartz, L.** (1950). *Théorie des distributions*. Hermann, Paris.
13. **Penrose, R.** (1955). "A Generalized Inverse for Matrices." *Mathematical Proceedings of the Cambridge Philosophical Society*, 51(3), 406–413.
14. **Kruskal, M. D.** (1960). "Maximal Extension of Schwarzschild Metric." *Physical Review*, 119(5), 1743–1745.
15. **Tikhonov, A. N.** (1963). "Solution of Incorrectly Formulated Problems and the Regularization Method." *Soviet Mathematics Doklady*, 4, 1035–1038.
16. **Lardy, L. J.** (1975). "A variation of successive approximations for linear equations involving unbounded operators." *Journal of Optimization Theory and Applications*, 17(1–2), 49–60.
17. **Groetsch, C. W.** (1984). *The Theory of Tikhonov Regularization for Fredholm Equations of the First Kind*. Research Notes in Mathematics, Vol. 105, Pitman, Boston.
18. **Knuth, D. E.** (1992). "Two Notes on Notation." *American Mathematical Monthly*, 99(5), 403–422.
19. **Setzer, A.** (1997). *Wheels*. Uppsala University Technical Report.
20. **Carlström, J.** (2004). "Wheels — On Division by Zero." *Mathematical Structures in Computer Science*, 14(1), 143–184.
21. **The mathlib Community** (2020). "The Lean Mathematical Library." *Proceedings of CPP 2020*, ACM, 367–381.
22. **de Moura, L. & Ullrich, S.** (2021). "The Lean 4 Theorem Prover and Programming Language." *Automated Deduction — CADE 28*, LNCS 12699, Springer, 625–635.
23. **Ramírez Tamayo, M. M.** (2026). *Riemann Dipolar Geometry: Stereographic North-Pole Compactification on $`S^3`$ and Clifford Torus Phase Dynamics*. Zenodo, DOI: [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170).
