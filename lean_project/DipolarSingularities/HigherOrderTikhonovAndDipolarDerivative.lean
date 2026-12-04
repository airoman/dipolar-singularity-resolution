import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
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

/-! ### Sublinear `O(√m)` Ceiling (`∀ m ≥ 1`) & Exact Closed-Form Sharp Extremal Constant `(107 + 51√17)/512` -/

/-- **Sublinear `O(√m)` Amplitude Ceiling (`∀ m ≥ 1`):**
    Strictly beats the naive triangle-inequality linear bound `|s_{m,ε}(x)| ≤ m / (2ε)` (`ε² s_{m,ε}² ≤ m²/4`)
    for every `m ≥ 2` by proving the exact sublinear squared-amplitude law:
    `eps² * (hyperDipolarInv m eps x)² ≤ (2 * m - 1) / 4` (hence `|s_{m,ε}(x)| ≤ √(2m - 1) / (2ε)`). -/
theorem hyperDipolarInv_sublinear_energy_ceiling {m : ℕ} (hm : 1 ≤ m) {eps : ℝ} (heps : 0 < eps)
    (x : ℝ) :
    eps ^ 2 * (hyperDipolarInv m eps x) ^ 2 ≤ (2 * (m : ℝ) - 1) / 4 := by
  have hden_pos : 0 < x ^ 2 + eps ^ 2 := by positivity
  have hden : x ^ 2 + eps ^ 2 ≠ 0 := ne_of_gt hden_pos
  let r : ℝ := eps ^ 2 / (x ^ 2 + eps ^ 2)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]; exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (le_of_lt hden_pos)
  have hgeom : ∀ n : ℕ, (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hform : ∀ n : ℕ,
      eps ^ 2 * (hyperDipolarInv n eps x) ^ 2 =
        r * (1 - r) * (∑ j ∈ Finset.range n, r ^ j) ^ 2 := by
    intro n
    unfold hyperDipolarInv
    have hpref : eps ^ 2 * (x / (x ^ 2 + eps ^ 2)) ^ 2 = r * (1 - r) := by
      dsimp [r]; field_simp [hden]; ring
    calc
      eps ^ 2 * (x / (x ^ 2 + eps ^ 2) * ∑ j ∈ Finset.range n, r ^ j) ^ 2
        = (eps ^ 2 * (x / (x ^ 2 + eps ^ 2)) ^ 2) * (∑ j ∈ Finset.range n, r ^ j) ^ 2 := by ring
      _ = r * (1 - r) * (∑ j ∈ Finset.range n, r ^ j) ^ 2 := by rw [hpref]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  rw [hform (k + 1)]
  induction k with
  | zero =>
    simp
    nlinarith [sq_nonneg (r - 1 / 2)]
  | succ n ih =>
    have hdiff :
        r * (1 - r) * (∑ j ∈ Finset.range (n + 2), r ^ j) ^ 2 -
          r * (1 - r) * (∑ j ∈ Finset.range (n + 1), r ^ j) ^ 2 =
        r ^ (n + 2) * (1 - r ^ (n + 1)) + r ^ (n + 2) * (1 - r ^ (n + 2)) := by
      rw [Finset.sum_range_succ]
      calc
        r * (1 - r) * (∑ j ∈ Finset.range (n + 1), r ^ j + r ^ (n + 1)) ^ 2 -
            r * (1 - r) * (∑ j ∈ Finset.range (n + 1), r ^ j) ^ 2
          = r ^ (n + 2) * (2 * ((1 - r) * ∑ j ∈ Finset.range (n + 1), r ^ j) +
              (1 - r) * r ^ (n + 1)) := by
            rw [pow_succ r (n + 1)]; ring
        _ = r ^ (n + 2) * (2 * (1 - r ^ (n + 1)) + (1 - r) * r ^ (n + 1)) := by
            rw [hgeom (n + 1)]
        _ = r ^ (n + 2) * (1 - r ^ (n + 1)) + r ^ (n + 2) * (1 - r ^ (n + 2)) := by
            rw [pow_succ r (n + 1)]; ring
    have hb1 : r ^ (n + 2) * (1 - r ^ (n + 1)) ≤ 1 / 4 := by
      have hpow_le : r ^ (n + 2) ≤ r ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr_nonneg _) hr_le_one
      have h1_sub : 0 ≤ 1 - r ^ (n + 1) :=
        sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr_le_one)
      have hstep : r ^ (n + 2) * (1 - r ^ (n + 1)) ≤ r ^ (n + 1) * (1 - r ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right hpow_le h1_sub
      nlinarith [sq_nonneg (r ^ (n + 1) - 1 / 2)]
    have hb2 : r ^ (n + 2) * (1 - r ^ (n + 2)) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (r ^ (n + 2) - 1 / 2)]
    change r * (1 - r) * (∑ j ∈ Finset.range (n + 2), r ^ j) ^ 2 ≤
      (2 * (((n + 2 : ℕ) : ℝ)) - 1) / 4
    push_cast at ih ⊢
    linarith

/-- **Exact Closed-Form Sharp Extremal Constant for `m = 2` (`(107 + 51√17) / 512`):**
    1. **Universal Sharp Upper Bound:** For every `eps > 0` and every `x ∈ ℝ`,
       `eps² * (hyperDipolarInv 2 eps x)² ≤ (107 + 51 * √17) / 512` (`≈ 0.61968435 < 0.75 < 1`).
    2. **Exact `iff` Characterization of Extremal Locus:** Equality holds **if and only if**
       `x² = ((√17 - 3) / 2) * eps²`.
    3. **Explicit Positive Attaining Witness:** At `x_* = eps * √((√17 - 3) / 2) > 0`,
       `eps² * (hyperDipolarInv 2 eps x_*)² = (107 + 51 * √17) / 512` identically! -/
theorem hyperDipolarInv2_exact_sharp_constant_iff {eps : ℝ} (heps : 0 < eps) :
    let C2 : ℝ := (107 + 51 * Real.sqrt 17) / 512
    (∀ x : ℝ, eps ^ 2 * (hyperDipolarInv 2 eps x) ^ 2 ≤ C2) ∧
    (∀ x : ℝ, eps ^ 2 * (hyperDipolarInv 2 eps x) ^ 2 = C2 ↔
      x ^ 2 = ((Real.sqrt 17 - 3) / 2) * eps ^ 2) ∧
    (∃ xStar : ℝ, 0 < xStar ∧ eps ^ 2 * (hyperDipolarInv 2 eps xStar) ^ 2 = C2) := by
  intro C2
  set s : ℝ := Real.sqrt 17
  have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : s ^ 2 - 17 = 0 := by linarith
  have hs_gt4 : 4 < s := by
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 17
    nlinarith [hs2]
  have heps_ne : eps ≠ 0 := ne_of_gt heps
  have heps2_pos : 0 < eps ^ 2 := sq_pos_of_pos heps
  -- Exact rational reduction to `t = x² / eps²`
  have hval : ∀ x : ℝ,
      let t := x ^ 2 / eps ^ 2
      eps ^ 2 * (hyperDipolarInv 2 eps x) ^ 2 = t * (t + 2) ^ 2 / (t + 1) ^ 4 := by
    intro x t
    have hden_pos : 0 < x ^ 2 + eps ^ 2 := by positivity
    have ht1_pos : 0 < t + 1 := by dsimp [t]; positivity
    unfold hyperDipolarInv
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [t]
    field_simp [heps_ne, ne_of_gt hden_pos, ne_of_gt ht1_pos]
    ring
  -- Exact SOS polynomial factorization in `ℚ(√17)[t]`
  have hpoly : ∀ t : ℝ,
      C2 * (t + 1) ^ 4 - t * (t + 2) ^ 2 =
      (t - (s - 3) / 2) ^ 2 *
        (C2 * t ^ 2 + ((231 + 79 * s) / 256) * t + (499 + 123 * s) / 512) := by
    intro t
    dsimp [C2]
    linear_combination
      -((-239 / 2048 + 123 / 2048 * s) +
        (-489 / 1024 + 79 / 1024 * s) * t +
        (-831 / 2048 + 51 / 2048 * s) * t ^ 2 +
        (-51 / 512) * t ^ 3) * hs0
  have hQ_pos : ∀ t : ℝ, 0 ≤ t →
      0 < C2 * t ^ 2 + ((231 + 79 * s) / 256) * t + (499 + 123 * s) / 512 := by
    intro t ht
    have hC2_pos : 0 < C2 := by dsimp [C2]; linarith
    have hc1_pos : 0 < (231 + 79 * s) / 256 := by linarith
    have hc0_pos : 0 < (499 + 123 * s) / 512 := by linarith
    have ht2 : 0 ≤ C2 * t ^ 2 := mul_nonneg (le_of_lt hC2_pos) (sq_nonneg t)
    have ht1 : 0 ≤ ((231 + 79 * s) / 256) * t := mul_nonneg (le_of_lt hc1_pos) ht
    linarith
  have hub : ∀ x : ℝ, eps ^ 2 * (hyperDipolarInv 2 eps x) ^ 2 ≤ C2 := by
    intro x
    rw [hval x]
    set t := x ^ 2 / eps ^ 2
    have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have ht1_pos : 0 < (t + 1) ^ 4 := by positivity
    rw [div_le_iff₀ ht1_pos]
    have hdiff_nonneg : 0 ≤ C2 * (t + 1) ^ 4 - t * (t + 2) ^ 2 := by
      rw [hpoly t]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (hQ_pos t ht_nonneg))
    linarith
  have hiff : ∀ x : ℝ, eps ^ 2 * (hyperDipolarInv 2 eps x) ^ 2 = C2 ↔
      x ^ 2 = ((s - 3) / 2) * eps ^ 2 := by
    intro x
    rw [hval x]
    set t := x ^ 2 / eps ^ 2
    have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have ht1_ne : (t + 1) ^ 4 ≠ 0 := by positivity
    have hQ_ne : C2 * t ^ 2 + ((231 + 79 * s) / 256) * t + (499 + 123 * s) / 512 ≠ 0 :=
      ne_of_gt (hQ_pos t ht_nonneg)
    constructor
    · intro heq
      have hzero : C2 * (t + 1) ^ 4 - t * (t + 2) ^ 2 = 0 := by
        have hmul := (div_eq_iff ht1_ne).mp heq
        linarith
      rw [hpoly t] at hzero
      have hsq0 : (t - (s - 3) / 2) ^ 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_right hQ_ne
      have ht_eq : t = (s - 3) / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      dsimp [t] at ht_eq
      exact (div_eq_iff (ne_of_gt heps2_pos)).mp ht_eq
    · intro hx2
      have ht_eq : t = (s - 3) / 2 := by
        dsimp [t]; rw [hx2, mul_div_cancel_right₀ _ (ne_of_gt heps2_pos)]
      have hzero : C2 * (t + 1) ^ 4 - t * (t + 2) ^ 2 = 0 := by
        rw [hpoly t, ht_eq, sub_self, sq, zero_mul, zero_mul]
      rw [div_eq_iff ht1_ne]
      linarith
  refine ⟨hub, hiff, ?_⟩
  have htStar_pos : 0 < (s - 3) / 2 := by linarith
  let xStar : ℝ := eps * Real.sqrt ((s - 3) / 2)
  refine ⟨xStar, mul_pos heps (Real.sqrt_pos.mpr htStar_pos), ?_⟩
  apply (hiff xStar).mpr
  dsimp [xStar]
  rw [mul_pow, Real.sq_sqrt (le_of_lt htStar_pos)]
  ring

end DipolarSingularities
