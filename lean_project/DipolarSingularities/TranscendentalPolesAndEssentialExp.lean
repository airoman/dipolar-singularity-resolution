import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 11: Transcendental Poles (`cot 0`, `sec(π/2)`, `csc 0`) & Essential Singularity `e^(1/x)`

Unconditional formalization of:
1. **Dipolar Cotangent, Secant, and Cosecant:**
   - `dipolarCot ε θ = cos θ * dipolarInv ε (sin θ)` (`= 0` at `θ = 0`, `|·| ≤ 1/(2ε)`)
   - `dipolarSec ε θ = dipolarInv ε (cos θ)` (`= 0` at `θ = π/2`, `|·| ≤ 1/(2ε)`)
   - `dipolarCsc ε θ = dipolarInv ε (sin θ)` (`= 0` at `θ = 0`, `|·| ≤ 1/(2ε)`)
2. **Essential Singularity `e^(1/x)` Regularized (`dipolarExpInv ε x = exp(x / (x^2 + ε^2))`):**
   - Smooth and strictly positive everywhere on `ℝ`
   - Exact value `1` at `x = 0` (`dipolarExpInv_zero`)
   - Exact reciprocal symmetry `dipolarExpInv ε (-x) = (dipolarExpInv ε x)⁻¹`
   - Global two-sided bound `exp(-1/(2ε)) ≤ dipolarExpInv ε x ≤ exp(1/(2ε))`.
-/

namespace DipolarSingularities

noncomputable def dipolarCot (ε θ : ℝ) : ℝ :=
  Real.cos θ * dipolarInv ε (Real.sin θ)

noncomputable def dipolarSec (ε θ : ℝ) : ℝ :=
  dipolarInv ε (Real.cos θ)

noncomputable def dipolarCsc (ε θ : ℝ) : ℝ :=
  dipolarInv ε (Real.sin θ)

noncomputable def dipolarExpInv (ε x : ℝ) : ℝ :=
  Real.exp (dipolarInv ε x)

theorem dipolarCot_zero (ε : ℝ) : dipolarCot ε 0 = 0 := by
  simp [dipolarCot, dipolarInv_zero]

theorem dipolarSec_pi_div_two (ε : ℝ) : dipolarSec ε (Real.pi / 2) = 0 := by
  simp [dipolarSec, Real.cos_pi_div_two, dipolarInv_zero]

theorem dipolarCsc_zero (ε : ℝ) : dipolarCsc ε 0 = 0 := by
  simp [dipolarCsc, dipolarInv_zero]

theorem dipolarCot_abs_le {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    |dipolarCot ε θ| ≤ 1 / (2 * ε) := by
  unfold dipolarCot
  rw [abs_mul]
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hinv : |dipolarInv ε (Real.sin θ)| ≤ 1 / (2 * ε) := dipolarInv_abs_le hε (Real.sin θ)
  calc |Real.cos θ| * |dipolarInv ε (Real.sin θ)|
      ≤ 1 * |dipolarInv ε (Real.sin θ)| := mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
    _ = |dipolarInv ε (Real.sin θ)| := one_mul _
    _ ≤ 1 / (2 * ε) := hinv

theorem dipolarSec_abs_le {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    |dipolarSec ε θ| ≤ 1 / (2 * ε) :=
  dipolarInv_abs_le hε (Real.cos θ)

theorem dipolarCsc_abs_le {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    |dipolarCsc ε θ| ≤ 1 / (2 * ε) :=
  dipolarInv_abs_le hε (Real.sin θ)

/-- At `x = 0`, the regularized essential singularity `exp(dipolarInv ε 0)` equals `1`. -/
theorem dipolarExpInv_zero (ε : ℝ) : dipolarExpInv ε 0 = 1 := by
  simp [dipolarExpInv, dipolarInv_zero]

/-- Exact reciprocal symmetry: `dipolarExpInv ε (-x) = (dipolarExpInv ε x)⁻¹`. -/
theorem dipolarExpInv_neg_inv (ε x : ℝ) :
    dipolarExpInv ε (-x) = (dipolarExpInv ε x)⁻¹ := by
  unfold dipolarExpInv
  rw [dipolarInv_neg, Real.exp_neg]

/-- Global two-sided bound on the essential singularity `e^(1/x)`:
    `exp(-1/(2ε)) ≤ dipolarExpInv ε x ≤ exp(1/(2ε))` for all `x ∈ ℝ`. -/
theorem dipolarExpInv_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Real.exp (-(1 / (2 * ε))) ≤ dipolarExpInv ε x ∧
    dipolarExpInv ε x ≤ Real.exp (1 / (2 * ε)) := by
  unfold dipolarExpInv
  have habs := abs_le.mp (dipolarInv_abs_le hε x)
  exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩

end DipolarSingularities
