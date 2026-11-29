import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import DipolarSingularities.DivisionByZeroAndProjectivePole

/-!
# Module 4: Exact Cancellation of `∞ - ∞` via Dipolar Past–Future Neutrality

This module formalizes Pillar 3 (`∞ - ∞`) unconditionally:
1. **Symmetric Principal-Value Cancellation** for the dipolar inverse:
   `dipolarInv ε x + dipolarInv ε (-x) = 0` for all `x ∈ ℝ` and `ε > 0`.
2. **Exact Discrete Past–Future Zero-Sum Neutrality:**
   Across any discrete interval of length `g ≥ 1`, the signed dipolar defect
   `D(k) = (g - k) - k` cancels identically: `∑_{k ∈ range g} ((g : ℝ) - 2 * k - 1) = 0`
   (equivalently, `∑_{k=1}^{g-1} ((g - k) - k) = 0`).
-/

namespace DipolarSingularities

open Finset

/-- Symmetric cancellation of the regularized dipolar inverse:
    `dipolarInv ε x + dipolarInv ε (-x) = 0` for all `x ∈ ℝ`, resolving `+∞ - ∞ = 0`. -/
theorem dipolarInv_symmetric_cancel (ε x : ℝ) :
    dipolarInv ε x + dipolarInv ε (-x) = 0 := by
  rw [dipolarInv_neg]
  ring

/-- Exact symmetric cancellation for any odd function `f (-x) = -f x`. -/
theorem odd_symmetric_cancel {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (x : ℝ) :
    f x + f (-x) = 0 := by
  rw [hodd x]
  ring

/-- Exact discrete dipolar zero-sum neutrality on any interval of length `g`:
    `∑_{k ∈ range g} ((g : ℝ) - 1 - 2 * k) = 0`. -/
theorem discrete_dipolar_neutrality (g : ℕ) :
    ∑ k ∈ range g, ((g : ℝ) - 1 - 2 * (k : ℝ)) = 0 := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ k ∈ range n, (((n + 1 : ℕ) : ℝ) - 1 - 2 * (k : ℝ)) =
        (∑ k ∈ range n, ((n : ℝ) - 1 - 2 * (k : ℝ))) + ∑ _k ∈ range n, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      ring
    rw [hsplit, ih]
    simp
    ring

end DipolarSingularities
