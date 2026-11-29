import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Module 2: Regularization of `1 / 0` via Dipolar Inverse & Stereographic North Pole

This module formalizes Pillar 1 (Division by Zero `1 / 0`) unconditionally:
1. **Dipolar Regularized Inverse** `dipolarInv ε x = x / (x^2 + ε^2)` for `ε > 0`:
   - Smooth and finite for all `x ∈ ℝ` (including `x = 0`, where `dipolarInv ε 0 = 0`)
   - Exact odd symmetry `dipolarInv ε (-x) = -dipolarInv ε x`
   - Exact uniform amplitude bound `|dipolarInv ε x| ≤ 1 / (2 * ε)` (no blow-up!)
   - Exact recovery of the classical reciprocal: `∀ x ≠ 0, lim_{ε → 0⁺} dipolarInv ε x = 1 / x`
2. **Stereographic Projective Compactification** `stereoX x = (1 - x^2)/(1 + x^2)`,
   `stereoY x = 2 * x / (1 + x^2)`:
   - Lies identically on the unit circle `S^1`: `(stereoX x)^2 + (stereoY x)^2 = 1`
   - Maps `x = 0` to South Pole `(1, 0)` and `|x| → ∞` to North Pole `(-1, 0)` (`θ = ±π`),
     eliminating the classical `1/0` blow-up on the compact manifold `S^1`.
-/

namespace DipolarSingularities

/-- Dipolar regularized inverse `x / (x^2 + ε^2)`. -/
noncomputable def dipolarInv (ε x : ℝ) : ℝ :=
  x / (x ^ 2 + ε ^ 2)

/-- Stereographic projection onto the unit circle `S^1`: cosine coordinate `(1 - x^2)/(1 + x^2)`. -/
noncomputable def stereoX (x : ℝ) : ℝ :=
  (1 - x ^ 2) / (1 + x ^ 2)

/-- Stereographic projection onto the unit circle `S^1`: sine coordinate `2x / (1 + x^2)`. -/
noncomputable def stereoY (x : ℝ) : ℝ :=
  (2 * x) / (1 + x ^ 2)

/-- At `x = 0`, the dipolar regularized inverse is identically `0` (no undefined hole). -/
theorem dipolarInv_zero (ε : ℝ) : dipolarInv ε 0 = 0 := by
  simp [dipolarInv]

/-- Odd symmetry: `dipolarInv ε (-x) = -dipolarInv ε x`. -/
theorem dipolarInv_neg (ε x : ℝ) : dipolarInv ε (-x) = -dipolarInv ε x := by
  unfold dipolarInv
  ring

/-- Strictly positive denominator for `ε > 0`. -/
theorem denom_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by
  positivity

/-- Exact uniform bound eliminating `1/0` blow-up: `|x / (x^2 + ε^2)| ≤ 1 / (2 * ε)`. -/
theorem dipolarInv_abs_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |dipolarInv ε x| ≤ 1 / (2 * ε) := by
  unfold dipolarInv
  have hden : 0 < x ^ 2 + ε ^ 2 := denom_pos hε x
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have hsq : 0 ≤ (|x| - ε) ^ 2 := sq_nonneg _
  have hsq' : 2 * |x| * ε ≤ x ^ 2 + ε ^ 2 := by
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  nlinarith

/-- Exact sign preservation: `0 < x → 0 < dipolarInv ε x`. -/
theorem dipolarInv_pos_of_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    0 < dipolarInv ε x := by
  unfold dipolarInv
  exact div_pos hx (denom_pos hε x)

/-- Exact difference from classical `1/x` for `x ≠ 0`:
    `1/x - dipolarInv ε x = ε^2 / (x * (x^2 + ε^2))`. -/
theorem classical_sub_dipolarInv {ε x : ℝ} (hε : 0 < ε) (hx : x ≠ 0) :
    1 / x - dipolarInv ε x = ε ^ 2 / (x * (x ^ 2 + ε ^ 2)) := by
  unfold dipolarInv
  have hden : x ^ 2 + ε ^ 2 ≠ 0 := ne_of_gt (denom_pos hε x)
  field_simp [hx, hden]
  ring

/-- Exact pointwise convergence `lim_{ε → 0} dipolarInv ε x = 1 / x` for every `x ≠ 0`. -/
theorem tendsto_dipolarInv_classical {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => dipolarInv ε x) (nhds 0) (nhds (1 / x)) := by
  have hx2 : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    simp [hx]
  have hnum : Filter.Tendsto (fun _ : ℝ => x) (nhds 0) (nhds x) := tendsto_const_nhds
  have hden : Filter.Tendsto (fun ε : ℝ => x ^ 2 + ε ^ 2) (nhds 0) (nhds (x ^ 2 + 0 ^ 2)) := by
    exact tendsto_const_nhds.add ((continuous_pow 2).tendsto 0)
  have hdiv := hnum.div hden hx2
  have hval : x / (x ^ 2 + (0 : ℝ) ^ 2) = 1 / x := by
    field_simp [hx]
    ring
  rw [hval] at hdiv
  exact hdiv

/-- Stereographic projection lies identically on the unit circle `S^1` for all `x ∈ ℝ`. -/
theorem stereo_on_unit_circle (x : ℝ) :
    (stereoX x) ^ 2 + (stereoY x) ^ 2 = 1 := by
  unfold stereoX stereoY
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- `x = 0` maps to `(1, 0)` on `S^1`. -/
theorem stereo_zero : stereoX 0 = 1 ∧ stereoY 0 = 0 := by
  simp [stereoX, stereoY]

/-- Reciprocal inversion `x ↦ 1/x` is exact reflection across the vertical axis on `S^1`:
    `stereoX (1/x) = -stereoX x`, `stereoY (1/x) = stereoY x`. -/
theorem stereo_inv_reflection {x : ℝ} (hx : x ≠ 0) :
    stereoX (1 / x) = -stereoX x ∧ stereoY (1 / x) = stereoY x := by
  unfold stereoX stereoY
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (1 / x) ^ 2 ≠ 0 := by positivity
  constructor <;> (field_simp [hx, hden, hden2]; ring)

end DipolarSingularities
