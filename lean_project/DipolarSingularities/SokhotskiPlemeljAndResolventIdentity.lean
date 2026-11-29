import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 15: Sokhotski–Plemelj Resolvent Identity & Principal Value Jump

Formalizes the causal and anticausal complex resolvents, real-axis jump identity,
Cauchy principal value average, and Pythagorean modulus identity.
-/

namespace DipolarSingularities

/-- Exact Sokhotski–Plemelj / Feynman Causal Propagator identity in ℂ:
    1 / (x - iε) = dipolarInv(ε, x) + i * (ε / (x² + ε²)).
    Demonstrates that the Dipolar Inverse is literally the real Cauchy Principal Value
    part, and the Lorentzian Dirac kernel is literally the imaginary part of the
    complex causal resolvent. -/
theorem sokhotski_plemelj_causal_resolvent
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ((x : ℂ) - Complex.I * (ε : ℂ))⁻¹ =
      ((dipolarInv ε x : ℝ) : ℂ) + Complex.I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden_pos : (0 : ℝ) < x ^ 2 + ε ^ 2 := by positivity
  have hden_ne : (x ^ 2 + ε ^ 2 : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hden_c : ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_ne
  have hne : (x : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := by
    intro h0
    have him : ((x : ℂ) - Complex.I * (ε : ℂ)).im = 0 := by rw [h0]; simp
    simp at him
    linarith
  apply inv_eq_of_mul_eq_one_right
  unfold dipolarInv
  push_cast
  have hmul :
      ((x : ℂ) - Complex.I * (ε : ℂ)) *
        ((x : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) +
          Complex.I * ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2))) =
      ((x : ℂ) ^ 2 - (Complex.I ^ 2) * (ε : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
    field_simp [hden_c]
    ring
  rw [hmul, Complex.I_sq]
  field_simp [hden_c]
  ring

/-- Conjugate Sokhotski–Plemelj identity:
    1 / (x + iε) = dipolarInv(ε, x) - i * (ε / (x² + ε²)). -/
theorem sokhotski_plemelj_anticausal_resolvent
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ((x : ℂ) + Complex.I * (ε : ℂ))⁻¹ =
      ((dipolarInv ε x : ℝ) : ℂ) - Complex.I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden_pos : (0 : ℝ) < x ^ 2 + ε ^ 2 := by positivity
  have hden_ne : (x ^ 2 + ε ^ 2 : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hden_c : ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_ne
  apply inv_eq_of_mul_eq_one_right
  unfold dipolarInv
  push_cast
  have hmul :
      ((x : ℂ) + Complex.I * (ε : ℂ)) *
        ((x : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) -
          Complex.I * ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2))) =
      ((x : ℂ) ^ 2 - (Complex.I ^ 2) * (ε : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
    field_simp [hden_c]
    ring
  rw [hmul, Complex.I_sq]
  field_simp [hden_c]
  ring

/-- Exact Sokhotski–Plemelj jump across the real axis:
    1/(x - iε) - 1/(x + iε) = 2i * ε / (x² + ε²) = 2πi * δ_ε(x). -/
theorem sokhotski_plemelj_real_axis_jump
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ((x : ℂ) - Complex.I * (ε : ℂ))⁻¹ - ((x : ℂ) + Complex.I * (ε : ℂ))⁻¹ =
      2 * Complex.I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  rw [sokhotski_plemelj_causal_resolvent hε x, sokhotski_plemelj_anticausal_resolvent hε x]
  ring

/-- Exact Cauchy Principal Value average:
    (1/(x - iε) + 1/(x + iε)) / 2 = dipolarInv(ε, x). -/
theorem sokhotski_plemelj_principal_value_average
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (((x : ℂ) - Complex.I * (ε : ℂ))⁻¹ + ((x : ℂ) + Complex.I * (ε : ℂ))⁻¹) / 2 =
      ((dipolarInv ε x : ℝ) : ℂ) := by
  rw [sokhotski_plemelj_causal_resolvent hε x, sokhotski_plemelj_anticausal_resolvent hε x]
  ring

/-- Exact squared-modulus identity unifying Dipolar Inverse (Principal Value) and
    Lorentzian Dirac kernel:
    dipolarInv(ε, x)² + (ε / (x² + ε²))² = 1 / (x² + ε²). -/
theorem sokhotski_plemelj_pythagorean_modulus
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    dipolarInv ε x ^ 2 + (ε / (x ^ 2 + ε ^ 2)) ^ 2 = 1 / (x ^ 2 + ε ^ 2) := by
  have hden : x ^ 2 + ε ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold dipolarInv
  field_simp [hden]

end DipolarSingularities
