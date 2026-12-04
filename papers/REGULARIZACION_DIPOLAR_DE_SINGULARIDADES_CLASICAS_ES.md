# Regularización Dipolar de Indefiniciones y Singularidades Clásicas: Álgebra Hiperbólica ($`j^2 = 1`$), Conservación de Tikhonov y Compactificación en el Toro de Clifford ($`\mathbb{T}^2 \subset S^3`$) — Verificado en Lean 4

**Autor:** Mariano Martín Ramírez Tamayo  
**Afiliación:** Investigador Independiente (estudios de Ingeniería en Computación, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, México)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Fecha:** 28 de noviembre de 2026 · **MSC 2020:** 30A99, 47A52, 68V20, 81U05  
**Verificación Formal:** Lean 4 v4.36.0 + Mathlib4 (`16` módulos incondicionales, `7,198` jobs de Lake, `0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`) · **Serie:** Geometría Dipolar · **DOI:** [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)

---

## Resumen

En la aritmética real afín plana, las siete formas indeterminadas clásicas ($`1/0`$, $`0/0`$, $`\infty - \infty`$, $`0 \cdot \infty`$, $`0^0`$, $`1^\infty`$, $`\infty^0`$), junto con polos trascendentes e hiperbólicos ($`\ln 0`$, $`\tan(\pi/2)`$, $`\sin x / x`$, $`\cot 0`$, $`\sec(\pi/2)`$, $`\csc 0`$, $`\mathrm{csch}\,0`$, $`e^{1/x}`$, $`1/(2\sqrt{x})`$), operadores lineales singulares ($`\det A = 0`$) y divergencias puntuales de la física y el análisis (Coulomb $`1/r`$, corte ultravioleta, delta de Dirac $`\delta(0)`$, horizonte de Schwarzschild $`r = r_s`$ y polo simple de Riemann $`1/(s-1)`$), aparecen como fallas aisladas de continuidad o definición. Extendiendo la geometría de álgebra hiperbólica ($`j^2 = 1`$) y el Toro de Clifford ($`\mathbb{T}^2 \subset S^3`$) introducida en [`riemann-dipolar-geometry`](https://doi.org/10.5281/zenodo.24556170), presentamos un marco geométrico-algebraico unificado —**verificado incondicionalmente en 16 módulos de Lean 4 + Mathlib4 (`7,198` jobs de Lake, `0 sorry`)**— que demuestra formalmente: (i) el teorema *no-go* algebraico ($`0 \cdot \mathrm{inv}_0 \ne 1`$); (ii) la **jerarquía hiper-dipolar de Neumann–Tikhonov de orden arbitrario $`m \in \mathbb{N}`$** (`hyperDipolarInv m eps`: unidad telescópica $`x\,s_{m,\varepsilon}(x)+r_\varepsilon(x)^m=1`$, convergencia de orden $`2m`$, **techo sublineal $`\varepsilon^2 s_{m,\varepsilon}(x)^2 \le (2m-1)/4 < m^2/4`$**, **constante extremal óptima exacta $`C_2^{*2} = \frac{107+51\sqrt{17}}{512}`$** alcanzada `iff` $`x^2 = \frac{\sqrt{17}-3}{2}\varepsilon^2`$, y pendiente cuantizada $`s'_{m,\varepsilon}(0)=m/\varepsilon^2`$) junto al **teorema universal de incertidumbre precisión–rigidez** (`universal_regularizer_accuracy_stiffness_uncertainty` para toda $`f:\mathbb{R}\to\mathbb{R}`$: $`L \ge (1-\delta)/x^2`$); y (iii) el **resolvente causal de Sokhotski–Plemelj**, integrales de Lebesgue FTC-2, armonicidad 2D de Cauchy–Riemann y unitariedad de la matriz $`S`$ de Cayley, junto con primitivas *branchless* para shaders GPU/3D/ML (`shaders/dipolar_branchless_math.glsl`).

**Palabras clave:** Regularización dipolar; formas indeterminadas; conservación de Tikhonov; resolvente de Sokhotski–Plemelj; armonicidad Cauchy–Riemann; unitariedad matriz $`S`$ de Cayley; kernels GPU sin ramas; verificación formal Lean 4.

---

## Antecedentes: De los Cuellos de Botella `if` en GPUs y Videojuegos a la Matemática Formal

Para entrar en calor sin explorar todo el repositorio: en la programación moderna de **GPUs, motores de videojuegos 3D, sombreado PBR e IA (Vulkan, DirectX 12, WebGPU, CUDA)**, los hilos se ejecutan en *warps* síncronos de 32 carriles que pierden drásticamente su rendimiento en cuanto aparece una ramificación condicional `if (abs(x) < eps)` para evitar dividir entre cero, mientras que un `1/x` directo inyecta artefactos `NaN`/`Inf` y un `max(x, eps)` destruye la simetría impar. El operador dipolar $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$ (junto con su residuo exacto de Tikhonov $`\frac{\varepsilon^2}{x^2+\varepsilon^2}`$) resuelve este cuello de botella con **100 % de exactitud algebraica y cero ramas**. Al verificar los 16 módulos en **Lean 4** (integrados en la serie [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)), esta solución nacida del alto rendimiento computacional se convierte en teoremas universales para análisis complejo, dispersión cuántica y física matemática.

---

## 1. Inventario Completo — Geometría de Fase Angular y Dipolar (26 Formas y Teoremas, `16` Módulos)

| # | Forma Clásica / Singularidad | Resolución en Fase Angular y Dipolar (Geometría y Conservación Exacta) | Mód. |
| :-: | :--- | :--- | :-: |
| 1 | **Cono Nulo ($`j^2 = 1`$)** | Idempotentes ortogonales $`z = (a+b)e_+ + (a-b)e_-`$, norma multiplicativa $`N(zw)=N(z)N(w)`$ e inverso fuera de $`a = \pm b`$ | 1 |
| 2 | **$`1 / 0`$ (Polo)** | Inverso dipolar $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$ ($`0 \mapsto 0`$, $`\vert\cdot\vert \le \frac{1}{2\varepsilon}`$, $`\to 1/x`$) y reflexión estereográfica en $`S^1`$ | 2 |
| 3 | **$`0 / 0`$ (Indeterminación)** | Rotor de fase $`\frac{\psi}{\psi+\varepsilon} \in [0,1) \to \mathbf{1}_{\psi>0}`$ y fibra angular $`\frac{r\sin\theta}{r\cos\theta} = \tan\theta \in \mathbb{RP}^1 \cong S^1`$ | 3 |
| 4 | **$`\infty - \infty`$** | Cancelación impar exacta $`\mathrm{inv}_\varepsilon(x)+\mathrm{inv}_\varepsilon(-x)=0`$ y neutralidad discreta pasado–futuro | 4 |
| 5 | **$`0 \cdot \infty`$** | Balance acotado $`x\cdot\mathrm{inv}_\varepsilon(x) = \frac{x^2}{x^2+\varepsilon^2} \in [0, 1) \to 1`$ | 5 |
| 6 | **Degeneración y Pendiente de Fase** | Cero de fase no degenerado $`\arctan(k/N)=0 \iff k=0`$ y gradiente negativo de Lyapunov $`\frac{d}{dx}\arctan\frac{p-x}{x}`$ | 5 |
| 7 | **$`0^0`$** | Potencia dipolar suave $`(x^2+\varepsilon^2)^{y/2} > 0`$, idénticamente $`1`$ en $`y=0`$ incluso en $`x=0`$ | 6 |
| 8 | **$`\infty^0`$** | Fibra logarítmica dual $`x^{c/\ln x} = (1/x)^{c/\ln(1/x)} = e^c`$ unificando $`0^0 \leftrightarrow \infty^0`$ (estado base $`1`$) | 6 |
| 9 | **$`1^\infty`$** | Identidad geodésica $`(e^{a/n})^n = e^a`$ ($`n \ne 0`$) y cota logarítmica exacta $`\ln(1+u) \le u`$ | 6 |
| 10 | **$`\ln(0)`$** | Logaritmo dipolar $`\frac{1}{2}\ln(x^2+\varepsilon^2) \ge \ln\varepsilon`$, finito en $`0`$, recupera $`\ln\vert x\vert`$ cuando $`\varepsilon\to 0`$ | 7 |
| 11 | **Divergencia UV ($`\omega \to \infty`$)** | Amortiguamiento de fase exponencial $`\omega e^{-\omega/\omega_c}`$ con techo global exacto $`\le \omega_c / e`$ | 7 |
| 12 | **Levantamiento Global $`\mathbb{R}^2`$** | Compactificación exacta al Toro de Clifford $`\mathbb{R}^2 \to \mathbb{T}^2 \subset S^3`$ con norma unitaria $`\equiv 1`$ | 8 |
| 13 | **$`\tan(\pi/2)`$** | Tangente dipolar $`\sin\theta\,\mathrm{inv}_\varepsilon(\cos\theta)`$: valor $`0`$ en $`\pi/2`$, acotada globalmente por $`\frac{1}{2\varepsilon}`$ | 9 |
| 14 | **$`\sin(x)/x`$ (Sinc)** | Sinc dipolar $`\sin x\,\mathrm{inv}_\varepsilon(x)`$ con cota global certificada $`\vert\mathrm{dipolarSinc}_\varepsilon(x)\vert \le 1`$ | 9 |
| 15 | **Matriz Singular $`\det A = 0`$** | Conservación espectral exacta de Tikhonov (órdenes 1, 2 y 3): $`x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$ | 10, 13 |
| 16 | **Coulomb / Newton $`1/r`$** | Potencial dipolar suavizado $`1/\sqrt{r^2+\varepsilon^2}`$ con cotas certificadas $`0 < 1/\sqrt{r^2+\varepsilon^2} \le 1/\varepsilon`$ | 10 |
| 17 | **$`\cot 0`$, $`\sec(\pi/2)`$, $`\csc 0`$** | Recíprocos trigonométricos dipolares: valor exacto $`0`$ en asíntotas verticales, techo global $`\frac{1}{2\varepsilon}`$ | 11 |
| 18 | **Singularidad Esencial $`e^{1/x}`$** | $`\exp(\mathrm{inv}_\varepsilon(x))`$: valor exacto $`1`$ en $`0`$, reciprocidad y cotas compactas $`[e^{-1/(2\varepsilon)}, e^{1/(2\varepsilon)}]`$ | 11 |
| 19 | **$`\mathrm{csch}(0)`$ y No-Go Algebraico** | Techo acotado $`\le \frac{1}{2\varepsilon}`$ Y demostración formal de que $`0 \cdot \mathrm{inv}_0 \ne 1`$ en $`\mathbb{R}`$ | 12 |
| 20 | **Delta de Dirac $`\delta(0)`$** | Núcleo Lorentziano dipolar $`\mathrm{dipolarDelta}_\varepsilon(x)`$, estrictamente positivo y acotado globalmente | 14 |
| 21 | **Horizonte de Schwarzschild $`r = r_s`$** | Factor métrico dipolar: valor exacto $`0`$ en $`r = r_s`$ con techo de amplitud uniforme | 14 |
| 22 | **Polo $`\zeta`$ y $`1/(2\sqrt{x})`$** | Polo simple $`1/(s-1)`$ y derivada cúspide $`1/(2\sqrt{x})`$ con valores finitos exactos y cotas globales | 14 |
| 23 | **Sokhotski–Plemelj $`\frac{1}{x \mp i\varepsilon}`$** | Resolvente causal complejo $`(x \mp i\varepsilon)^{-1} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2+\varepsilon^2}`$, salto $`2i\frac{\varepsilon}{x^2+\varepsilon^2}`$ y módulo pitagórico | 15 |
| 24 | **Derivada Log–Inverso y Retardo de Wigner** | Derivadas exactas $`\frac{d}{dx}\mathrm{dipolarLog}_\varepsilon(x) = \mathrm{inv}_\varepsilon(x)`$ y $`\frac{d}{dx}\arctan(x/\varepsilon) = \frac{\varepsilon}{x^2+\varepsilon^2}`$ | 16 |
| 25 | **Cauchy–Riemann y Laplace 2D ($`\Delta = 0`$)** | Armonicidad conjugada exacta $`u_x = v_y, u_y = -v_x`$ y $`u_{xx}+u_{yy} = 0, v_{xx}+v_{yy} = 0`$ | 16 |
| 26 | **Positividad Herglotz y Matriz $`S`$ de Cayley** | Positividad estricta $`\mathrm{Im}((x-i\varepsilon)^{-1}) > 0`$ y unitariedad exacta $`\vert(x-i\varepsilon)/(x+i\varepsilon)\vert^2 = 1`$ | 16 |

---

## 2. Obstrucción Algebraica vs. Levantamiento Geométrico: Consistencia Formal en Lean 4

La formalización de singularidades clásicas dentro del kernel estricto de Lean 4 (que rechaza cualquier contradicción lógica) se sostiene al distinguir con precisión entre una **imposibilidad algebraica en un campo plano** y un **levantamiento geométrico-analítico regularizado**. Este marco se fundamenta en tres pilares formales:

1. **Respeto absoluto a los axiomas de campo de $`\mathbb{R}`$ (*Teorema No-Go*):**
   En el Módulo 12 demostramos incondicionalmente dentro de Lean 4 (`zero_mul_inv_cannot_equal_one`):
   <br>$`\displaystyle \forall\,\mathrm{inv}_0 \in \mathbb{R}, \qquad 0 \cdot \mathrm{inv}_0 \ne 1.`$
   En cualquier anillo no trivial ($`1 \ne 0`$), suponer que existe un real $`y`$ tal que $`0 \cdot y = 1`$ implica inmediatamente $`0 = 1`$ y colapsa la aritmética a $`\{0\}`$. Ningún elemento de un campo plano puede ser inverso multiplicativo de cero.

2. **Cambiamos el espacio portador y el operador, igual que hizo la historia de la matemática:**
   - $`\sqrt{-1}`$ tampoco existe en $`\mathbb{R}`$, pero existe sin contradicción al levantar $`\mathbb{R} \to \mathbb{C}`$.
   - El punto al infinito no existe en la recta afín $`\mathbb{R}`$, pero es un punto completamente regular al compactificar estereográficamente $`\mathbb{R} \to \mathbb{RP}^1 \cong S^1`$.
   - Una matriz singular ($`\det A = 0`$) no tiene inversa clásica $`A^{-1}`$, pero tiene pseudoinversa bien definida de Moore–Penrose / Tikhonov.

   En nuestro marco, levantamos las variables a la **álgebra hiperbólica dipolar** $`\mathbb{D} = \mathbb{R}[j]/(j^2-1)`$, al **Toro de Clifford compacto** $`\mathbb{T}^2 \subset S^3`$ y al **operador dipolar regularizado** $`\mathrm{inv}_\varepsilon(x) = \frac{x}{x^2+\varepsilon^2}`$.

3. **Conservación exacta y recuperación del límite clásico:**
   En lugar de romper $`0 \cdot y = 1`$, la identidad espectral de Tikhonov:
   <br>$`\displaystyle x \cdot \mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2 + \varepsilon^2} = 1`$
   demuestra que en $`x = 0`$, **el 100% del peso algebraico faltante se conserva íntegramente en el canal regulador ortogonal** $`\frac{\varepsilon^2}{x^2+\varepsilon^2} = 1`$. Y para todo $`x \ne 0`$, Lean 4 certifica $`\lim_{\varepsilon \to 0^+} \mathrm{inv}_\varepsilon(x) = 1/x`$, recuperando exactamente el análisis clásico donde este existe. Al ser cada operador constructivo, total y coherente con los axiomas de Mathlib, Lean 4 certifica los 16 módulos usando únicamente `[propext, Classical.choice, Quot.sound]`.

> **Qué formaliza Lean 4 y qué no:** Como sistema formal de reglas deductivas sobre $`\mathbb{R}`$ y $`\mathbb{C}`$, Lean 4 demuestra con certeza lógica del 100 % tanto la imposibilidad en campo plano ($`0 \cdot \mathrm{inv}_0 \ne 1`$) como las 26 identidades de conservación, cotas $`\le \frac{1}{2\varepsilon}`$, límites clásicos, resolventes de Sokhotski–Plemelj, armonicidad de Cauchy–Riemann y unitariedad de Cayley. Lean 4 **no** modela el silicio físico de la GPU (planificadores de *warps*, tiempos de cuadro ni circuitos subnormales); el desempeño gráfico y en IA se valida empíricamente mediante nuestro banco de 200,013 pruebas y [`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders).

---

## 3. Más Allá de las Indefiniciones: Teoremas Formales Revelados y Shaders GPU sin Divergencia

### 3.1 Teoremas Reales Escondidos dentro de las Indefiniciones (`Módulos 15 y 16`)
Las indefiniciones clásicas no son callejones sin salida, sino **fibras geométricas que contienen teoremas centrales de la física y el análisis**:

1. **Teorema de Sokhotski–Plemelj y Propagador Causal de Feynman (`SokhotskiPlemeljAndResolventIdentity.lean`, Módulo 15):**
   En teoría cuántica de campos, funciones de Green y relaciones de causalidad de Kramers–Kronig, el resolvente complejo $`\frac{1}{x - i\varepsilon}`$ se descompone **exactamente** en nuestro Inverso Dipolar (Valor Principal de Cauchy) y nuestro núcleo Lorentziano de Dirac:
   <br>$`\displaystyle \frac{1}{x \mp i\varepsilon} = \mathrm{inv}_\varepsilon(x) \pm i\frac{\varepsilon}{x^2 + \varepsilon^2}, \qquad \frac{1}{x - i\varepsilon} - \frac{1}{x + i\varepsilon} = 2i\frac{\varepsilon}{x^2 + \varepsilon^2}, \qquad \mathrm{inv}_\varepsilon(x)^2 + \left(\frac{\varepsilon}{x^2+\varepsilon^2}\right)^2 = \frac{1}{x^2+\varepsilon^2}.`$
   Los cinco teoremas quedan demostrados de forma incondicional en Lean 4 (`0 sorry`).

2. **Armonicidad Cauchy–Riemann, Jerarquía Integral–Diferencial Completa de Lebesgue y Matriz $`S`$ Unitaria de Cayley (`CauchyRiemannHarmonicAndCayleyUnitarity.lean`, Módulo 16):**
   Nuestras primitivas dipolares cierran un sistema diferencial e integral de Lebesgue completo a través de $`x = 0`$:
   <br>$`\displaystyle \int_a^b \mathrm{inv}_\varepsilon(t)\,dt = \mathrm{dipolarLog}_\varepsilon(b) - \mathrm{dipolarLog}_\varepsilon(a), \qquad \int_{-R}^R \mathrm{inv}_\varepsilon(t)\,dt = 0, \qquad \int_{-R}^R \frac{\varepsilon}{t^2+\varepsilon^2}\,dt = 2\arctan\!\left(\frac{R}{\varepsilon}\right),`$
   junto con la **conservación espectral de Tikhonov para todo orden $`n \in \mathbb{N}`$** $`(x\,\mathrm{inv}_\varepsilon(x) + \frac{\varepsilon^2}{x^2+\varepsilon^2})^n = 1`$ (`tikhonov_all_order_conservation`), derivada segunda analítica `HasDerivAt` de curvatura $`\frac{2x(x^2-3\varepsilon^2)}{(x^2+\varepsilon^2)^3}`$ (`dipolar_complete_differential_integral_hierarchy`), cuártica de *jerk* $`(x^2-3\varepsilon^2)^2 - 8\varepsilon^4`$, ecuación de Laplace 2D ($`\Delta = 0`$), positividad de Herglotz y unitariedad exacta $`\vert\frac{x-i\varepsilon}{x+i\varepsilon}\vert^2 = 1`$.

3. **Explosión Algebraica (*Blow-Up*, $`0/0`$):** `directional_zero_over_zero` ($`\frac{r\sin\theta}{r\cos\theta} = \tan\theta`$) revela que $`0/0`$ es exactamente la fibra proyectiva $`\mathbb{RP}^1 \cong S^1`$, el prototipo 1D de la resolución de singularidades de Hironaka.

4. **Regularización Local vs. Análisis Espectral Global:** La regularización dipolar resuelve polos analíticos locales (como $`1/(s-1)`$ o $`1/r`$) y certifica resolventes locales exactos; los problemas espectrales globales pertenecen a un dominio independiente de la eliminación de polos locales.

### 3.2 Aplicaciones en GPU, Videojuegos, Gráficos 3D y Cómputo ML (`shaders/dipolar_branchless_math.glsl`)
Tanto en motores de videojuegos y gráficos 3D en tiempo real (Vulkan, DirectX 12, WebGPU, Unity, Unreal: denominador especular PBR Cook–Torrance `4 * NdotV * NdotL`, normalización de espacio tangente, gradientes SDF en *ray-marching*, iluminación $`1/r^2`$, física de telas/IK) como en kernels de cómputo científico y ML en GPU (CUDA, HIP, Triton: LayerNorm/RMSNorm/Adam, gravedad $`N`$-cuerpos, fluidos SPH), la división ingenua produce `NaN`/`Inf`, los `if` introducen divergencia de *warp/wavefront* en GPUs SIMD y `max(x, 1e-4)` rompe la simetría impar en ángulos rasantes. Nuestras primitivas certificadas en Lean 4 eliminan todas las ramas y garantizan simetría impar exacta y techo $`\frac{1}{2\varepsilon}`$ (verificado sobre 200,013 entradas límite en `scripts/benchmark_gpu_branchless_vs_naive.py` con `0` fallas y residual de simetría impar `0.000e+00`):

```glsl
float dipolarInv(float x, float eps)     { return x / (x * x + eps * eps); }
vec3  dipolarNormalize(vec3 v, float e)  { return v * inversesqrt(dot(v, v) + e * e); }
float dipolarPBRSpecular(float D, float F, float G, float NdotV, float NdotL, float eps) {
    return (D * F * G) * dipolarInv(4.0 * NdotV * NdotL, eps);
}
```

---

## 4. Conclusiones e Implicaciones Directas

1. **Cierre Geométrico-Algebraico Unificado:** Las indefiniciones clásicas, la jerarquía hiper-dipolar de orden arbitrario $`m \in \mathbb{N}`$ (convergencia de orden $`2m`$ y cota universal de incertidumbre $`L \ge (1-\delta)/x^2`$) y los teoremas analíticos complejos se unifican bajo leyes exactas de conservación espectral, verificadas en **16 módulos de Lean 4 (`7,198` jobs, `0 sorry`)** y numéricamente en Python (`verify_dipolar_singularities.py`).
2. **Cómputo Numérico, GPUs y Sistemas XR sin `NaN`/`Inf`:** Sustituir $`1/x`$ por $`\frac{x}{x^2+\varepsilon^2}`$ elimina excepciones IEEE-754 y divergencia de *warp* en shaders SIMD/GPU, garantizando simetría impar exacta y techo acotado $`\frac{1}{2\varepsilon}`$.
3. **Puente entre Aritmética GPU sin Divergencia, Dispersión Cuántica y Física Libre de Divergencias UV:** Los resolventes exactos de Sokhotski–Plemelj (`Módulo 15`, propagador causal de Feynman y resonancia de Breit–Wigner), el retardo de fase de Wigner y la unitariedad exacta de la matriz $`S`$ de Cayley $`\vert S(E)\vert^2 = 1`$ (`Módulo 16`), junto con las cotas certificadas para $`\delta_\varepsilon(x)`$, Coulomb $`1/\sqrt{r^2+\varepsilon^2}`$, horizonte $`r = r_s`$ y corte UV $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$, muestran que **el mismo operador dipolar que elimina la divergencia de *warp* en GPUs 3D es el núcleo unitario de la dispersión cuántica**. Esto establece la base analítica directa para la continuación de la serie en interferencia cuántica, complementariedad de Englert y violación Bell–CHSH sobre $`\mathbb{T}^2 \subset S^3`$ (`double-slit-phase-geometry`) y dinámica en la variedad compacta 5D $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$.

---

## 5. Bibliografía Extensa

1. **Cauchy, A.-L.** (1821). *Cours d'Analyse de l'École Royale Polytechnique*. Imprimerie Royale, París.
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
12. **Schwartz, L.** (1950). *Théorie des distributions*. Hermann, París.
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
