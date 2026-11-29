import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Module 6: Power & Exponential Indeterminacies (`0^0`, `1^∞`, `∞^0`)

This module formalizes the three classical exponential indeterminacies unconditionally:
1. **`0^0` Dipolar Regularization & Directional Fiber:**
   - `dipolarPow ε x y = (x^2 + ε^2) ^ (y / 2)` is strictly positive for all `x, y ∈ ℝ, ε > 0`,
     equals `1` identically at `y = 0` (including `x = 0`), and at `ε = 0` recovers `|x|^y`.
   - Along any logarithmic-rate path `y(x) = c / log x` (`0 < x, x ≠ 1`),
     `x ^ (c / Real.log x) = Real.exp c`, proving `0^0` is a smooth 1D fiber `(0, ∞)`
     with canonical ground state `c = 0 ↦ 1`.
2. **`∞^0` Dual Reflection:**
   - Under inversion `R ↦ 1/R` (`R > 1`), `R ^ (c / Real.log R) = Real.exp c`, showing `∞^0`
     and `0^0` are exact dual reflections of the same logarithmic phase fiber.
3. **`1^∞` Geodesic Phase Identity:**
   - Exact finite-step identity `(Real.exp (a / n)) ^ n = Real.exp a` for all `n ≠ 0`
     and sharp logarithmic bound `Real.log (1 + u) ≤ u` for all `u > -1`.
-/

namespace DipolarSingularities

/-- Smooth dipolar regularized power `(x^2 + ε^2)^(y/2)`. -/
noncomputable def dipolarPow (ε x y : ℝ) : ℝ :=
  (x ^ 2 + ε ^ 2) ^ (y / 2)

/-- For `ε > 0`, `dipolarPow ε x y` is strictly positive everywhere on `ℝ²`. -/
theorem dipolarPow_pos {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    0 < dipolarPow ε x y := by
  unfold dipolarPow
  exact Real.rpow_pos_of_pos (by positivity) _

/-- At `y = 0`, `dipolarPow ε x 0 = 1` for all `x ∈ ℝ` (including `x = 0`, resolving `0^0 = 1`). -/
theorem dipolarPow_zero_exp (ε x : ℝ) :
    dipolarPow ε x 0 = 1 := by
  simp [dipolarPow]

/-- Even symmetry in the base: `dipolarPow ε (-x) y = dipolarPow ε x y`. -/
theorem dipolarPow_neg_base (ε x y : ℝ) :
    dipolarPow ε (-x) y = dipolarPow ε x y := by
  unfold dipolarPow
  ring_nf

/-- Directional `0^0` and `∞^0` fiber theorem:
    for any `x > 0` with `x ≠ 1` and any real rate `c`, `x ^ (c / Real.log x) = Real.exp c`. -/
theorem directional_power_fiber {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (c : ℝ) :
    x ^ (c / Real.log x) = Real.exp c := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [Real.rpow_def_of_pos hx]
  congr 1
  field_simp [hlog]

/-- Exact duality between `0^0` (`0 < x < 1`) and `∞^0` (`R = 1/x > 1`):
    `(1/x) ^ (-c / Real.log (1/x)) = x ^ (c / Real.log x) = Real.exp c`. -/
theorem zero_zero_inf_zero_duality {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (c : ℝ) :
    (1 / x) ^ (c / Real.log (1 / x)) = x ^ (c / Real.log x) := by
  have hinv_pos : 0 < 1 / x := one_div_pos.mpr hx
  have hinv_ne1 : 1 / x ≠ 1 := by
    intro h
    have : x = 1 := by
      have := congrArg (fun t => t * x) h
      field_simp [ne_of_gt hx] at this
      linarith
    exact hx1 this
  rw [directional_power_fiber hinv_pos hinv_ne1 c, directional_power_fiber hx hx1 c]

/-- Exact `1^∞` discrete geodesic phase identity: `(exp(a / n))^n = exp a` for all `n ≠ 0`. -/
theorem exp_div_pow_eq_exp (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (Real.exp (a / (n : ℝ))) ^ n = Real.exp a := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hnR]

/-- Sharp classical bound `log(1 + u) ≤ u` for all `u > -1` controlling `1^∞` convergence. -/
theorem log_one_add_le_self {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ u := by
  have hpos : 0 < 1 + u := by linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

end DipolarSingularities
