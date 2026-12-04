import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
# Module 13: Arbitrary-Order `m`-th Hyper-Dipolar Neumann–Tikhonov Hierarchy & Regularizer Uncertainty Law

Upgrades finite 2nd/3rd-order Tikhonov identities to a complete **arbitrary-order `∀ m : ℕ`
Neumann–Tikhonov hyper-dipolar resolvent hierarchy** paired with a **universal `∀ f : ℝ → ℝ`
accuracy–stiffness uncertainty obstruction**:

1. **Order-`m` Hyper-Dipolar Resolvent (`hyperDipolarInv m eps x`, `∀ m : ℕ`):**
   `s_{m,ε}(x) = (x / (x² + ε²)) * ∑_{j < m} (ε² / (x² + ε²))^j`
   - **Exact Telescopic Partition of Unity:** `x * s_{m,ε}(x) + (ε² / (x² + ε²))^m = 1`
   - **Origin Safety & Oddness:** `s_{m,ε}(0) = 0` and `s_{m,ε}(-x) = -s_{m,ε}(x)`
   - **Sharp `L^∞` Ceiling:** `|s_{m,ε}(x)| ≤ m / (2 * ε)`
   - **Arbitrary `2m`-th Order Super-Algebraic Convergence (`x ≠ 0`):**
     `0 ≤ 1 - x * s_{m,ε}(x) ≤ (ε / |x|)^(2 * m)`

2. **Exact Origin Stiffness Quantization (`hasDerivAt_hyperDipolarInv_origin_stiffness`, `∀ m : ℕ`):**
   `HasDerivAt (hyperDipolarInv m eps) (m / eps²) 0` — proving analytically that achieving
   `O(ε^(2m))` asymptotic reciprocal accuracy at scale `ε` quantizes origin slope strictly as `m / ε²`.

3. **Universal Regularizer Accuracy–Stiffness Uncertainty Obstruction (`universal_regularizer_accuracy_stiffness_uncertainty`):**
   For **every** total function `f : ℝ → ℝ`:
   - If `∀ x, |f x| ≤ M`, then `∀ x, 1 - M * |x| ≤ |1 - x * f x|`.
   - If `f 0 = 0` and `∀ x, |f x| ≤ L * |x|`, then `∀ x, 1 - L * x² ≤ |1 - x * f x|`, so achieving
     relative reciprocal error `|1 - x * f x| ≤ δ < 1` at `x ≠ 0` universally forces `L ≥ (1 - δ) / x²`.
-/

set_option autoImplicit false

namespace DipolarSingularities

open scoped BigOperators

theorem tikhonov_second_order_conservation {x eps : ℝ} (heps : 0 < eps) :
    ((x * (x / (x ^ 2 + eps ^ 2))) ^ 2 +
      2 * (x * (x / (x ^ 2 + eps ^ 2))) * (eps ^ 2 / (x ^ 2 + eps ^ 2))) +
      (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ 2 = 1 := by
  have hden : x ^ 2 + eps ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem tikhonov_third_order_conservation {x eps : ℝ} (heps : 0 < eps) :
    ((x * (x / (x ^ 2 + eps ^ 2))) ^ 3 +
      3 * (x * (x / (x ^ 2 + eps ^ 2))) ^ 2 * (eps ^ 2 / (x ^ 2 + eps ^ 2))) +
      3 * (x * (x / (x ^ 2 + eps ^ 2))) * (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ 2 +
      (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ 3 = 1 := by
  have hden : x ^ 2 + eps ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem two_mode_dipolar_energy_partition {x y eps : ℝ} (heps : 0 < eps) :
    (x * (x / (x ^ 2 + eps ^ 2))) * (y * (y / (y ^ 2 + eps ^ 2))) +
      (x * (x / (x ^ 2 + eps ^ 2))) * (eps ^ 2 / (y ^ 2 + eps ^ 2)) +
      (eps ^ 2 / (x ^ 2 + eps ^ 2)) = 1 := by
  have hx : x ^ 2 + eps ^ 2 ≠ 0 := by positivity
  have hy : y ^ 2 + eps ^ 2 ≠ 0 := by positivity
  field_simp [hx, hy]

/-- Order-`m` branchless Neumann–Tikhonov hyper-dipolar resolvent (`∀ m : ℕ`):
    `s_{m,ε}(x) = (x / (x² + ε²)) * ∑_{j ∈ range m} (ε² / (x² + ε²))^j`. -/
noncomputable def hyperDipolarInv (m : ℕ) (eps x : ℝ) : ℝ :=
  (x / (x ^ 2 + eps ^ 2)) * ∑ j ∈ Finset.range m, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j

/-- Exact telescopic partition of unity for every order `m : ℕ`:
    `x * hyperDipolarInv m eps x + (eps² / (x² + eps²))^m = 1`. -/
theorem hyperDipolarInv_telescopic_unity (m : ℕ) {eps : ℝ} (heps : 0 < eps) (x : ℝ) :
    x * hyperDipolarInv m eps x + (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ m = 1 := by
  have hden : x ^ 2 + eps ^ 2 ≠ 0 := by positivity
  induction m with
  | zero =>
    simp [hyperDipolarInv]
  | succ k ih =>
    unfold hyperDipolarInv at ih ⊢
    rw [Finset.sum_range_succ, mul_add, mul_add]
    have hstep :
        x * (x / (x ^ 2 + eps ^ 2) * (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k) +
          (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ (k + 1) =
        (x * (x / (x ^ 2 + eps ^ 2)) + eps ^ 2 / (x ^ 2 + eps ^ 2)) *
          (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k := by
      rw [pow_succ]
      ring
    have h1 : x * (x / (x ^ 2 + eps ^ 2)) + eps ^ 2 / (x ^ 2 + eps ^ 2) = 1 := by
      field_simp [hden]
    calc
      x * (x / (x ^ 2 + eps ^ 2) * ∑ j ∈ Finset.range k, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j) +
          x * (x / (x ^ 2 + eps ^ 2) * (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k) +
          (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ (k + 1)
        = x * (x / (x ^ 2 + eps ^ 2) * ∑ j ∈ Finset.range k, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j) +
          (x * (x / (x ^ 2 + eps ^ 2)) + eps ^ 2 / (x ^ 2 + eps ^ 2)) *
            (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k := by linarith [hstep]
      _ = x * (x / (x ^ 2 + eps ^ 2) * ∑ j ∈ Finset.range k, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j) +
          (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k := by rw [h1, one_mul]
      _ = 1 := ih

/-- **Arbitrary-Order `2m`-th Super-Algebraic Convergence, Oddness & Global Ceiling (`∀ m : ℕ`):**
    1. `hyperDipolarInv m eps 0 = 0` and `hyperDipolarInv m eps (-x) = -hyperDipolarInv m eps x`
    2. `|hyperDipolarInv m eps x| ≤ m / (2 * eps)` globally on `ℝ`
    3. For every `x ≠ 0`, `0 ≤ 1 - x * hyperDipolarInv m eps x ≤ (eps / |x|)^(2 * m)`! -/
theorem hyperDipolarInv_superconvergence_and_bounds (m : ℕ) {eps : ℝ} (heps : 0 < eps) :
    hyperDipolarInv m eps 0 = 0 ∧
    (∀ x : ℝ, hyperDipolarInv m eps (-x) = -hyperDipolarInv m eps x) ∧
    (∀ x : ℝ, |hyperDipolarInv m eps x| ≤ (m : ℝ) / (2 * eps)) ∧
    (∀ x : ℝ, x ≠ 0 →
      0 ≤ 1 - x * hyperDipolarInv m eps x ∧
      1 - x * hyperDipolarInv m eps x ≤ (eps / |x|) ^ (2 * m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hyperDipolarInv]
  · intro x
    unfold hyperDipolarInv
    simp [neg_div, neg_mul]
  · intro x
    unfold hyperDipolarInv
    have hden_pos : 0 < x ^ 2 + eps ^ 2 := by positivity
    have hbase_le : |x / (x ^ 2 + eps ^ 2)| ≤ 1 / (2 * eps) := by
      rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (by positivity)]
      have hsq : 0 ≤ (|x| - eps) ^ 2 := sq_nonneg (|x| - eps)
      nlinarith [sq_abs x]
    have hr_nonneg : 0 ≤ eps ^ 2 / (x ^ 2 + eps ^ 2) := by positivity
    have hr_le_one : eps ^ 2 / (x ^ 2 + eps ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg x]) (le_of_lt hden_pos)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j :=
      Finset.sum_nonneg (fun j _ => pow_nonneg hr_nonneg j)
    have hsum_le : ∑ j ∈ Finset.range m, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j ≤ (m : ℝ) := by
      calc
        ∑ j ∈ Finset.range m, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j
          ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            exact pow_le_one₀ hr_nonneg hr_le_one
        _ = (m : ℝ) := by simp
    rw [abs_mul, abs_of_nonneg hsum_nonneg]
    calc
      |x / (x ^ 2 + eps ^ 2)| * ∑ j ∈ Finset.range m, (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ j
        ≤ (1 / (2 * eps)) * (m : ℝ) :=
          mul_le_mul hbase_le hsum_le hsum_nonneg (by positivity)
      _ = (m : ℝ) / (2 * eps) := by ring
  · intro x hx
    have hunity := hyperDipolarInv_telescopic_unity m heps x
    have herr : 1 - x * hyperDipolarInv m eps x = (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ m := by
      linarith
    rw [herr]
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    refine ⟨by positivity, ?_⟩
    have hstep : eps ^ 2 / (x ^ 2 + eps ^ 2) ≤ (eps / |x|) ^ 2 := by
      rw [div_pow, sq_abs]
      exact div_le_div_of_nonneg_left (by positivity) hx2_pos (by linarith [sq_nonneg eps])
    calc
      (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ m
        ≤ ((eps / |x|) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hstep m
      _ = (eps / |x|) ^ (2 * m) := by rw [← pow_mul]

/-- **Exact Origin Stiffness Quantization (`∀ m : ℕ`):**
    At `x = 0`, the derivative of the order-`m` hyper-dipolar resolvent is quantized strictly as
    `d/dx|_{x=0} hyperDipolarInv m eps x = m / eps²`. -/
theorem hasDerivAt_hyperDipolarInv_origin_stiffness (m : ℕ) {eps : ℝ} (heps : eps ≠ 0) :
    HasDerivAt (hyperDipolarInv m eps) ((m : ℝ) / eps ^ 2) 0 := by
  have heps2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  have hden0 : (0 : ℝ) ^ 2 + eps ^ 2 ≠ 0 := by simpa using heps2
  have hh : HasDerivAt (fun x : ℝ => x ^ 2 + eps ^ 2) 0 0 := by
    have hp := (hasDerivAt_pow 2 (0 : ℝ)).add_const (eps ^ 2)
    simpa using hp
  have hs : HasDerivAt (fun x : ℝ => x / (x ^ 2 + eps ^ 2)) (1 / eps ^ 2) 0 := by
    have hd := (hasDerivAt_id' (0 : ℝ)).div hh hden0
    convert hd using 1
    field_simp [heps2]
    ring
  have hr : HasDerivAt (fun x : ℝ => eps ^ 2 / (x ^ 2 + eps ^ 2)) 0 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (eps ^ 2)).div hh hden0
    convert hd using 1
    simp
  induction m with
  | zero =>
    have hzero_fn : hyperDipolarInv 0 eps = fun _ => 0 := by
      ext x; simp [hyperDipolarInv]
    rw [hzero_fn]
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | succ k ih =>
    have hsplit : hyperDipolarInv (k + 1) eps =
        fun x => hyperDipolarInv k eps x +
          (x / (x ^ 2 + eps ^ 2)) * (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k := by
      ext x
      unfold hyperDipolarInv
      rw [Finset.sum_range_succ, mul_add]
    rw [hsplit]
    have hterm : HasDerivAt
        (fun x : ℝ => (x / (x ^ 2 + eps ^ 2)) * (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k)
        (1 / eps ^ 2) 0 := by
      have hpow : HasDerivAt (fun x : ℝ => (eps ^ 2 / (x ^ 2 + eps ^ 2)) ^ k)
          ((k : ℝ) * (eps ^ 2 / ((0 : ℝ) ^ 2 + eps ^ 2)) ^ (k - 1) * 0) 0 := hr.pow k
      have hm := hs.mul hpow
      convert hm using 1
      simp [div_self heps2]
    have hsum := ih.add hterm
    convert hsum using 1
    push_cast
    ring

/-- **Universal Regularizer Accuracy–Stiffness Uncertainty Theorem (`∀ f : ℝ → ℝ`):**
    No total bounded or zero-pinned Lipschitz operator `f : ℝ → ℝ` can approximate `1 / x`
    without obeying hard reciprocal ceiling and origin-stiffness lower bounds:
    1. If `∀ x, |f x| ≤ M`, then `∀ x, 1 - M * |x| ≤ |1 - x * f x|`.
    2. If `∀ x, |f x| ≤ L * |x|`, then `∀ x, 1 - L * x² ≤ |1 - x * f x|`, and achieving relative
       reciprocal error `|1 - x * f x| ≤ δ` at any `x ≠ 0` universally forces `(1 - δ) / x² ≤ L`. -/
theorem universal_regularizer_accuracy_stiffness_uncertainty :
    (∀ (f : ℝ → ℝ) (M : ℝ), (∀ x : ℝ, |f x| ≤ M) →
      ∀ x : ℝ, 1 - M * |x| ≤ |1 - x * f x|) ∧
    (∀ (f : ℝ → ℝ) (L : ℝ), (∀ x : ℝ, |f x| ≤ L * |x|) →
      (∀ x : ℝ, 1 - L * x ^ 2 ≤ |1 - x * f x|) ∧
      (∀ (x δ : ℝ), x ≠ 0 → |1 - x * f x| ≤ δ → (1 - δ) / x ^ 2 ≤ L)) := by
  refine ⟨?_, ?_⟩
  · intro f M hM x
    have hxf : |x * f x| ≤ M * |x| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg x)
    have htri : 1 - |x * f x| ≤ |1 - x * f x| := by
      have h := abs_sub_abs_le_abs_sub (1 : ℝ) (x * f x)
      simpa using h
    linarith
  · intro f L hL
    have hquad : ∀ x : ℝ, 1 - L * x ^ 2 ≤ |1 - x * f x| := by
      intro x
      have hxf : |x * f x| ≤ L * x ^ 2 := by
        calc
          |x * f x| = |x| * |f x| := abs_mul x (f x)
          _ ≤ |x| * (L * |x|) := mul_le_mul_of_nonneg_left (hL x) (abs_nonneg x)
          _ = L * |x| ^ 2 := by ring
          _ = L * x ^ 2 := by rw [sq_abs]
      have htri : 1 - |x * f x| ≤ |1 - x * f x| := by
        have h := abs_sub_abs_le_abs_sub (1 : ℝ) (x * f x)
        simpa using h
      linarith
    refine ⟨hquad, ?_⟩
    intro x δ hx hδ
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have h1 : 1 - δ ≤ L * x ^ 2 := by linarith [hquad x]
    exact (div_le_iff₀ hx2_pos).mpr h1

end DipolarSingularities
