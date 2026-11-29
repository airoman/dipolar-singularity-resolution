import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 9: Trigonometric Poles (`tan(π/2)`) & Removable `sin(x)/x` Singularity

This module formalizes two classical trigonometric singularities unconditionally:
1. **Dipolar Tangent `dipolarTan ε θ = sin θ * dipolarInv ε (cos θ)`:**
   - Finite everywhere on `ℝ` (including `θ = π/2`, where `cos(π/2) = 0` and `dipolarTan ε (π/2) = 0`)
   - Uniformly bounded by `1 / (2 * ε)` for all `θ ∈ ℝ`
   - Recovers `Real.tan θ` as `ε → 0` whenever `Real.cos θ ≠ 0`.
2. **Dipolar Sinc `dipolarSinc ε x = Real.sin x * dipolarInv ε x`:**
   - Finite everywhere on `ℝ`
   - Strictly bounded by `|dipolarSinc ε x| ≤ 1` for all `x ∈ ℝ, ε > 0` (using `|sin x| ≤ |x|`)
   - Recovers `Real.sin x / x` as `ε → 0` for every `x ≠ 0`.
-/

namespace DipolarSingularities

/-- Dipolar regularized tangent `sin θ * cos θ / (cos² θ + ε²)`. -/
noncomputable def dipolarTan (ε θ : ℝ) : ℝ :=
  Real.sin θ * dipolarInv ε (Real.cos θ)

/-- Dipolar regularized sinc `sin x * x / (x² + ε²)`. -/
noncomputable def dipolarSinc (ε x : ℝ) : ℝ :=
  Real.sin x * dipolarInv ε x

/-- At the classical pole `θ = π/2`, `dipolarTan ε (π/2) = 0` (no vertical asymptote). -/
theorem dipolarTan_pi_div_two (ε : ℝ) :
    dipolarTan ε (Real.pi / 2) = 0 := by
  unfold dipolarTan
  rw [Real.cos_pi_div_two, dipolarInv_zero, mul_zero]

/-- Uniform global bound eliminating the `tan(π/2)` blow-up: `|dipolarTan ε θ| ≤ 1 / (2 * ε)`. -/
theorem dipolarTan_abs_le {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    |dipolarTan ε θ| ≤ 1 / (2 * ε) := by
  unfold dipolarTan
  rw [abs_mul]
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hinv : |dipolarInv ε (Real.cos θ)| ≤ 1 / (2 * ε) := dipolarInv_abs_le hε (Real.cos θ)
  have hinv0 : 0 ≤ |dipolarInv ε (Real.cos θ)| := abs_nonneg _
  calc |Real.sin θ| * |dipolarInv ε (Real.cos θ)|
      ≤ 1 * |dipolarInv ε (Real.cos θ)| := mul_le_mul_of_nonneg_right hsin hinv0
    _ = |dipolarInv ε (Real.cos θ)| := one_mul _
    _ ≤ 1 / (2 * ε) := hinv

/-- Exact recovery of `Real.tan θ` as `ε → 0` whenever `Real.cos θ ≠ 0`. -/
theorem tendsto_dipolarTan_classical {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => dipolarTan ε θ) (nhds 0) (nhds (Real.tan θ)) := by
  unfold dipolarTan
  have h := (tendsto_const_nhds (x := Real.sin θ)).mul (tendsto_dipolarInv_classical hcos)
  have hval : Real.sin θ * (1 / Real.cos θ) = Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    ring
  rw [hval] at h
  exact h

/-- Uniform global bound on the regularized `sin(x)/x` sinc function:
    `|dipolarSinc ε x| ≤ 1` for all `x ∈ ℝ` and `ε > 0`. -/
theorem dipolarSinc_abs_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |dipolarSinc ε x| ≤ 1 := by
  unfold dipolarSinc dipolarInv
  have hden : 0 < x ^ 2 + ε ^ 2 := denom_pos hε x
  rw [abs_mul, abs_div, abs_of_pos hden]
  have hsin : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have hmul : |Real.sin x| * |x| ≤ |x| * |x| :=
    mul_le_mul_of_nonneg_right hsin (abs_nonneg x)
  have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  rw [hsq] at hmul
  rw [mul_div_assoc', div_le_one hden]
  nlinarith

/-- Exact recovery of `Real.sin x / x` as `ε → 0` for every `x ≠ 0`. -/
theorem tendsto_dipolarSinc_classical {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => dipolarSinc ε x) (nhds 0) (nhds (Real.sin x / x)) := by
  unfold dipolarSinc
  have h := (tendsto_const_nhds (x := Real.sin x)).mul (tendsto_dipolarInv_classical hx)
  have hval : Real.sin x * (1 / x) = Real.sin x / x := by ring
  rw [hval] at h
  exact h

end DipolarSingularities
