import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 14: Physical & Analytic Singularities (Dirac Delta, Schwarzschild Horizon, Zeta Pole & `1/(2√x)`)

Completes the encyclopedic catalog of dipolar singularity resolutions unconditionally:
1. **Dirac Delta `δ(0)` (`dipolarDelta ε x = ε / (π * (x^2 + ε^2))`):**
   Strictly positive, even, and globally bounded by `1 / (π * ε)` (finite peak at `x = 0`).
2. **Schwarzschild Horizon `1 / (1 - r_s / r)` at `r = r_s`:**
   `dipolarSchwarzschild ε r r_s = r * dipolarInv ε (r - r_s)` vanishes cleanly at `r = r_s`
   and satisfies `|dipolarSchwarzschild ε r r_s| ≤ |r| / (2 * ε)` (no horizon blow-up!).
3. **Riemann Zeta Simple Pole `1 / (s - 1)` at `s = 1`:**
   `dipolarZetaPole ε s = dipolarInv ε (s - 1)` equals `0` at `s = 1` and is bounded by `1 / (2 * ε)`.
4. **Branch-Point Derivative `1 / (2√x)` at `x = 0`:**
   `dipolarSqrtDeriv ε x = 1 / (2 * √(x^2 + ε^2))` satisfies `0 < · ≤ 1 / (2 * ε)` globally.
-/

namespace DipolarSingularities

/-- Lorentzian dipolar Dirac delta `ε / (π * (x^2 + ε^2))`. -/
noncomputable def dipolarDelta (ε x : ℝ) : ℝ :=
  ε / (Real.pi * (x ^ 2 + ε ^ 2))

/-- Dipolar regularized Schwarzschild metric factor `r / (r - r_s)` at horizon `r = r_s`. -/
noncomputable def dipolarSchwarzschild (ε r r_s : ℝ) : ℝ :=
  r * dipolarInv ε (r - r_s)

/-- Dipolar regularized simple pole `1 / (s - 1)` (e.g. `ζ(s)` at `s = 1`). -/
noncomputable def dipolarZetaPole (ε s : ℝ) : ℝ :=
  dipolarInv ε (s - 1)

/-- Dipolar regularized square-root derivative `1 / (2 * √(x^2 + ε^2))`. -/
noncomputable def dipolarSqrtDeriv (ε x : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (x ^ 2 + ε ^ 2))

theorem dipolarDelta_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < dipolarDelta ε x ∧ dipolarDelta ε x ≤ 1 / (Real.pi * ε) := by
  unfold dipolarDelta
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * (x ^ 2 + ε ^ 2) := by positivity
  constructor
  · exact div_pos hε hden
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [sq_nonneg x]

theorem dipolarSchwarzschild_horizon (ε r_s : ℝ) :
    dipolarSchwarzschild ε r_s r_s = 0 := by
  unfold dipolarSchwarzschild
  rw [sub_self, dipolarInv_zero, mul_zero]

theorem dipolarSchwarzschild_abs_le {ε : ℝ} (hε : 0 < ε) (r r_s : ℝ) :
    |dipolarSchwarzschild ε r r_s| ≤ |r| / (2 * ε) := by
  unfold dipolarSchwarzschild
  rw [abs_mul, div_eq_mul_inv, ← one_div]
  exact mul_le_mul_of_nonneg_left (dipolarInv_abs_le hε (r - r_s)) (abs_nonneg r)

theorem dipolarZetaPole_at_one (ε : ℝ) :
    dipolarZetaPole ε 1 = 0 := by
  unfold dipolarZetaPole
  rw [sub_self, dipolarInv_zero]

theorem dipolarZetaPole_abs_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |dipolarZetaPole ε s| ≤ 1 / (2 * ε) :=
  dipolarInv_abs_le hε (s - 1)

theorem dipolarSqrtDeriv_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < dipolarSqrtDeriv ε x ∧ dipolarSqrtDeriv ε x ≤ 1 / (2 * ε) := by
  unfold dipolarSqrtDeriv
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (denom_pos hε x)
  have hle : ε ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq (le_of_lt hε)).symm
      _ ≤ Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  constructor
  · exact one_div_pos.mpr (by positivity)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

end DipolarSingularities
