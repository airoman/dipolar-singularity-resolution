import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 5: Exponential Indeterminacies (`0 · ∞`, `0^0`) & Phase Curvature (`arctan`)

This module formalizes Pillars 4 & 5 unconditionally:
1. **Regularized `0 · ∞` Product:**
   `x * dipolarInv ε x = x^2 / (x^2 + ε^2)` is strictly bounded in `[0, 1)`, equals `0` at `x = 0`,
   and converges to `1` as `ε → 0` for every `x ≠ 0`.
2. **Non-Degenerate Phase-Zero Theorem (`arctan`):**
   For any `N > 0` and `k ∈ ℝ`, `Real.arctan (k / N) = 0 ↔ k = 0`.
3. **Exact Phase-Gradient Law:**
   Inside a fixed interval with target `p > 0`, the derivative of `θ(x) = arctan((p - x) / x)`
   for `x > 0` is strictly negative and equals `-p / (x^2 + (p - x)^2) < 0`.
-/

namespace DipolarSingularities

/-- Regularized `0 · ∞` product `x * dipolarInv ε x = x^2 / (x^2 + ε^2)`. -/
theorem mul_dipolarInv_eq (ε x : ℝ) :
    x * dipolarInv ε x = x ^ 2 / (x ^ 2 + ε ^ 2) := by
  unfold dipolarInv
  ring

/-- The regularized `0 · ∞` product is bounded in `[0, 1)` for all `x ∈ ℝ, ε > 0`. -/
theorem mul_dipolarInv_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ x * dipolarInv ε x ∧ x * dipolarInv ε x < 1 := by
  rw [mul_dipolarInv_eq]
  have hden : 0 < x ^ 2 + ε ^ 2 := denom_pos hε x
  constructor
  · positivity
  · rw [div_lt_one hden]
    nlinarith

/-- For every `x ≠ 0`, `lim_{ε → 0} x * dipolarInv ε x = 1`. -/
theorem tendsto_mul_dipolarInv_one {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => x * dipolarInv ε x) (nhds 0) (nhds 1) := by
  have h := (tendsto_const_nhds (x := x)).mul (tendsto_dipolarInv_classical hx)
  have hval : x * (1 / x) = 1 := by field_simp [hx]
  rw [hval] at h
  exact h

/-- Non-degenerate phase-zero theorem: for `N > 0`, `arctan (k / N) = 0 ↔ k = 0`. -/
theorem arctan_div_eq_zero_iff {N : ℝ} (hN : 0 < N) (k : ℝ) :
    Real.arctan (k / N) = 0 ↔ k = 0 := by
  constructor
  · intro h
    have htan := congrArg Real.tan h
    rw [Real.tan_arctan, Real.tan_zero] at htan
    exact (div_eq_zero_iff.mp htan).resolve_right (ne_of_gt hN)
  · intro hk
    rw [hk, zero_div, Real.arctan_zero]

/-- Exact phase-gradient law: for `x > 0` and target `p`,
    `d/dx [arctan((p - x)/x)] = -p / (x^2 + (p - x)^2)`. -/
theorem hasDerivAt_phase_angle {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.arctan ((p - t) / t))
      (-p / (x ^ 2 + (p - x) ^ 2)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hnum : HasDerivAt (fun t : ℝ => p - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub p
  have hquot : HasDerivAt (fun t : ℝ => (p - t) / t) ((-1 * x - (p - x) * 1) / x ^ 2) x :=
    hnum.div (hasDerivAt_id x) hxne
  have hcomp := hquot.arctan
  convert hcomp using 1
  have hden : x ^ 2 + (p - x) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + ((p - x) / x) ^ 2 ≠ 0 := by positivity
  field_simp [hxne, hden, hden2]
  ring

end DipolarSingularities
