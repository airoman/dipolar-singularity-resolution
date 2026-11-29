import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Module 7: Logarithmic Singularity (`ln 0`) & Ultraviolet Phase Cutoff

This module formalizes:
1. **Dipolar Regularized Logarithm** `dipolarLog ε x = (1/2) * Real.log (x^2 + ε^2)` (`ε > 0`):
   - Finite everywhere on `ℝ` (including `x = 0`, where `dipolarLog ε 0 = Real.log ε`)
   - Exact even symmetry `dipolarLog ε (-x) = dipolarLog ε x`
   - Exact global lower bound `Real.log ε ≤ dipolarLog ε x` (eliminating `-∞` blow-up!)
   - Exact pointwise recovery `lim_{ε → 0} dipolarLog ε x = Real.log |x|` for every `x ≠ 0`.
2. **Ultraviolet Phase-Cutoff Bound:**
   - For any cutoff scale `ω_c > 0` and frequency `ω ≥ 0`,
     `ω * Real.exp (-ω / ω_c) ≤ ω_c / Real.exp 1`, eliminating UV divergence.
-/

namespace DipolarSingularities

/-- Dipolar regularized logarithm `(1/2) * log(x^2 + ε^2)`. -/
noncomputable def dipolarLog (ε x : ℝ) : ℝ :=
  (1 / 2) * Real.log (x ^ 2 + ε ^ 2)

/-- At `x = 0` (`ε > 0`), `dipolarLog ε 0 = Real.log ε` (finite, no `-∞` singularity). -/
theorem dipolarLog_zero {ε : ℝ} (_hε : 0 < ε) :
    dipolarLog ε 0 = Real.log ε := by
  unfold dipolarLog
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.log_pow]
  ring

/-- Even symmetry: `dipolarLog ε (-x) = dipolarLog ε x`. -/
theorem dipolarLog_neg (ε x : ℝ) :
    dipolarLog ε (-x) = dipolarLog ε x := by
  unfold dipolarLog
  ring_nf

/-- Global lower bound eliminating the `-∞` blow-up of `log(0)`:
    `Real.log ε ≤ dipolarLog ε x` for all `x ∈ ℝ` and `ε > 0`. -/
theorem log_le_dipolarLog {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Real.log ε ≤ dipolarLog ε x := by
  rw [← dipolarLog_zero hε]
  unfold dipolarLog
  have h1 : 0 < (0 : ℝ) ^ 2 + ε ^ 2 := by positivity
  have h2 : (0 : ℝ) ^ 2 + ε ^ 2 ≤ x ^ 2 + ε ^ 2 := by nlinarith
  have hlog : Real.log ((0 : ℝ) ^ 2 + ε ^ 2) ≤ Real.log (x ^ 2 + ε ^ 2) :=
    Real.log_le_log h1 h2
  exact mul_le_mul_of_nonneg_left hlog (by norm_num)

/-- Exact recovery of `log |x|` as `ε → 0` for every `x ≠ 0`. -/
theorem tendsto_dipolarLog_classical {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => dipolarLog ε x) (nhds 0) (nhds (Real.log |x|)) := by
  have hpos : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [hx]
  have hinner : Filter.Tendsto (fun ε : ℝ => x ^ 2 + ε ^ 2) (nhds 0) (nhds (x ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add ((continuous_pow 2).tendsto 0)
  have hlog : Filter.Tendsto (fun ε : ℝ => Real.log (x ^ 2 + ε ^ 2)) (nhds 0)
      (nhds (Real.log (x ^ 2 + 0 ^ 2))) :=
    (Real.continuousAt_log hpos).tendsto.comp hinner
  have hmul : Filter.Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + ε ^ 2)) (nhds 0)
      (nhds ((1 / 2 : ℝ) * Real.log (x ^ 2 + 0 ^ 2))) :=
    tendsto_const_nhds.mul hlog
  have hval : (1 / 2 : ℝ) * Real.log (x ^ 2 + (0 : ℝ) ^ 2) = Real.log |x| := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, ← sq_abs x, Real.log_pow]
    ring
  rw [hval] at hmul
  exact hmul

/-- Ultraviolet phase-cutoff bound: for all `ω ≥ 0` and `ω_c > 0`,
    `ω * exp(-ω / ω_c) ≤ ω_c / exp 1`. -/
theorem uv_phase_cutoff_bound {ω ω_c : ℝ} (_hω : 0 ≤ ω) (hc : 0 < ω_c) :
    ω * Real.exp (-ω / ω_c) ≤ ω_c / Real.exp 1 := by
  have hexp_pos : 0 < Real.exp (ω / ω_c) := Real.exp_pos _
  have h1 : 1 + (ω / ω_c - 1) ≤ Real.exp (ω / ω_c - 1) := by
    linarith [Real.add_one_le_exp (ω / ω_c - 1)]
  have h2 : ω / ω_c ≤ Real.exp (ω / ω_c) / Real.exp 1 := by
    rw [← Real.exp_sub]
    linarith
  have h3 : ω * Real.exp (-ω / ω_c) = (ω / ω_c) * ω_c * (Real.exp (ω / ω_c))⁻¹ := by
    rw [neg_div, Real.exp_neg]
    field_simp [ne_of_gt hc]
  rw [h3]
  have h4 : (ω / ω_c) * (Real.exp (ω / ω_c))⁻¹ ≤ (Real.exp 1)⁻¹ := by
    rw [mul_inv_le_iff₀ hexp_pos]
    calc ω / ω_c ≤ Real.exp (ω / ω_c) / Real.exp 1 := h2
      _ = (Real.exp 1)⁻¹ * Real.exp (ω / ω_c) := by ring
  have h5 : (ω / ω_c) * ω_c * (Real.exp (ω / ω_c))⁻¹ ≤ ω_c * (Real.exp 1)⁻¹ := by
    have := mul_le_mul_of_nonneg_left h4 (le_of_lt hc)
    linarith
  rw [div_eq_mul_inv]
  exact h5

end DipolarSingularities
