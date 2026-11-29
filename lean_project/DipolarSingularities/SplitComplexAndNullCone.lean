import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Module 1: Split-Complex (Dipolar) Algebra `j^2 = 1` & Minkowski Null Cone

This module formalizes the commutative split-complex algebra `ℝ[j]/(j^2 - 1)`
underlying dipolar past-future regularization:
* Exact algebraic operations (`add`, `mul`, `neg`, `conj`)
* Hyperbolic quadratic norm `hNorm (a + b j) = a^2 - b^2` and its multiplicativity
* Exact characterization of the Minkowski null cone (`hNorm z = 0 ↔ a = b ∨ a = -b`)
* Orthogonal idempotent decomposition `e_+ = (1 + j)/2`, `e_- = (1 - j)/2`
  satisfying `e_+^2 = e_+`, `e_-^2 = e_-`, `e_+ * e_- = 0`, `e_+ + e_- = 1`
* Exact dipolar inverse outside the null cone (`hNorm z ≠ 0 → z * z⁻¹ = 1`).
-/

namespace DipolarSingularities

/-- A split-complex (dipolar) number `a + b * j` with `j^2 = 1`. -/
@[ext]
structure SplitComplex where
  re : ℝ
  hyp : ℝ

namespace SplitComplex

def zero : SplitComplex := ⟨0, 0⟩
def one : SplitComplex := ⟨1, 0⟩
def j : SplitComplex := ⟨0, 1⟩

def add (z w : SplitComplex) : SplitComplex :=
  ⟨z.re + w.re, z.hyp + w.hyp⟩

def neg (z : SplitComplex) : SplitComplex :=
  ⟨-z.re, -z.hyp⟩

def sub (z w : SplitComplex) : SplitComplex :=
  ⟨z.re - w.re, z.hyp - w.hyp⟩

def mul (z w : SplitComplex) : SplitComplex :=
  ⟨z.re * w.re + z.hyp * w.hyp, z.re * w.hyp + z.hyp * w.re⟩

def smul (c : ℝ) (z : SplitComplex) : SplitComplex :=
  ⟨c * z.re, c * z.hyp⟩

def conj (z : SplitComplex) : SplitComplex :=
  ⟨z.re, -z.hyp⟩

/-- Hyperbolic (Minkowski) quadratic norm `a^2 - b^2`. -/
def hNorm (z : SplitComplex) : ℝ :=
  z.re ^ 2 - z.hyp ^ 2

/-- Positive null-cone idempotent `e_+ = (1 + j)/2`. -/
noncomputable def ePlus : SplitComplex := ⟨1 / 2, 1 / 2⟩

/-- Negative null-cone idempotent `e_- = (1 - j)/2`. -/
noncomputable def eMinus : SplitComplex := ⟨1 / 2, -1 / 2⟩

/-- Exact inverse outside the Minkowski null cone (`hNorm z ≠ 0`). -/
noncomputable def inv (z : SplitComplex) : SplitComplex :=
  smul (1 / hNorm z) (conj z)

/-- Fundamental hyperbolic unit identity `j^2 = 1`. -/
theorem j_sq_eq_one : mul j j = one := by
  ext <;> simp [mul, j, one]

theorem mul_comm (z w : SplitComplex) : mul z w = mul w z := by
  ext <;> simp [mul] <;> ring

theorem mul_assoc (z w u : SplitComplex) : mul (mul z w) u = mul z (mul w u) := by
  ext <;> simp [mul] <;> ring

theorem mul_one (z : SplitComplex) : mul z one = z := by
  ext <;> simp [mul, one]

theorem one_mul (z : SplitComplex) : mul one z = z := by
  ext <;> simp [mul, one]

/-- Conjugation product equals the hyperbolic norm on the real axis. -/
theorem mul_conj (z : SplitComplex) : mul z (conj z) = ⟨hNorm z, 0⟩ := by
  ext <;> simp [mul, conj, hNorm] <;> ring

/-- Multiplicativity of the hyperbolic norm: `N(z * w) = N(z) * N(w)`. -/
theorem hNorm_mul (z w : SplitComplex) : hNorm (mul z w) = hNorm z * hNorm w := by
  simp [hNorm, mul]
  ring

/-- Exact characterization of the Minkowski null cone: `N(z) = 0 ↔ a = b ∨ a = -b`. -/
theorem hNorm_eq_zero_iff (z : SplitComplex) :
    hNorm z = 0 ↔ z.re = z.hyp ∨ z.re = -z.hyp := by
  unfold hNorm
  constructor
  · intro h
    have hfac : (z.re - z.hyp) * (z.re + z.hyp) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- Idempotent identities on the Minkowski null cone. -/
theorem ePlus_sq : mul ePlus ePlus = ePlus := by
  ext <;> simp [mul, ePlus] <;> norm_num

theorem eMinus_sq : mul eMinus eMinus = eMinus := by
  ext <;> simp [mul, eMinus] <;> norm_num

theorem ePlus_mul_eMinus : mul ePlus eMinus = zero := by
  ext <;> simp [mul, ePlus, eMinus, zero] <;> norm_num

theorem ePlus_add_eMinus : add ePlus eMinus = one := by
  ext <;> simp [add, ePlus, eMinus, one] <;> norm_num

/-- Every split-complex number decomposes uniquely into null-cone coordinates
    `z = (a + b) e_+ + (a - b) e_-`. -/
theorem idempotent_decomposition (z : SplitComplex) :
    add (smul (z.re + z.hyp) ePlus) (smul (z.re - z.hyp) eMinus) = z := by
  ext <;> simp [add, smul, ePlus, eMinus] <;> ring

/-- Exact algebraic inverse outside the null cone: `hNorm z ≠ 0 → z * z⁻¹ = 1`. -/
theorem mul_inv_cancel (z : SplitComplex) (hz : hNorm z ≠ 0) :
    mul z (inv z) = one := by
  ext
  · simp [mul, inv, smul, conj, one, hNorm] at hz ⊢
    field_simp [hz]
    ring
  · simp [mul, inv, smul, conj, one, hNorm] at hz ⊢
    field_simp [hz]
    ring

end SplitComplex
end DipolarSingularities
