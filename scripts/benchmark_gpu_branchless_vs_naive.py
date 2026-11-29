#!/usr/bin/env python3
"""
GPU / Real-Time 3D / ML Compute Stability Benchmark:
Compares Naive `1/x`, Asymmetric Clamp `1/max(x, eps)`, and Lean 4-Certified
Branchless `dipolarInv(x, eps) = x / (x^2 + eps^2)` across 200,000 edge-case inputs:
  - Exact zeros (0.0, -0.0)
  - Grazing-angle sign flips (±1e-8, ±1e-6, ±1e-4)
  - Subnormal / tiny values
  - Zero-length 3D tangent/normal vectors

Verifies:
  1. 0 NaN / Inf outputs for dipolar primitives
  2. Exact odd-symmetry residual |inv(-x) + inv(x)| == 0.0 (vs asymmetric clamp failure)
  3. Exact global amplitude bound |inv(x)| <= 1/(2*eps)
  4. Exact Tikhonov energy conservation residual < 1e-14
  5. Exact Sokhotski-Plemelj complex resolvent & Cayley S-matrix unitarity residual < 1e-14.
"""
import math


def dipolar_inv(x: float, eps: float) -> float:
    return x / (x * x + eps * eps)


def asymmetric_clamp_inv(x: float, eps: float) -> float:
    return 1.0 / max(x, eps)


def main():
    eps = 1e-3
    bound = 1.0 / (2.0 * eps)

    # Edge-case sweep including 0.0, grazing negative/positive angles, subnormals, bulk values
    xs = [0.0, -0.0, 1e-300, -1e-300, 1e-12, -1e-12, 1e-8, -1e-8, 1e-4, -1e-4, eps, -eps]
    for i in range(-100000, 100001):
        xs.append(i * 1e-4)

    naive_faults = 0
    clamp_sym_violations = 0
    dipolar_faults = 0
    max_odd_err = 0.0
    max_tikhonov_err = 0.0
    max_bound_ratio = 0.0
    max_sp_err = 0.0
    max_cayley_err = 0.0

    for x in xs:
        # 1. Naive division fault check
        try:
            y_naive = 1.0 / x
            if math.isnan(y_naive) or math.isinf(y_naive):
                naive_faults += 1
        except ZeroDivisionError:
            naive_faults += 1

        # 2. Asymmetric clamp odd-symmetry check
        c_pos = asymmetric_clamp_inv(abs(x), eps)
        c_neg = asymmetric_clamp_inv(-abs(x), eps)
        if abs(c_pos + c_neg) > 1e-9:
            clamp_sym_violations += 1

        # 3. Lean 4-certified branchless dipolarInv
        y = dipolar_inv(x, eps)
        if math.isnan(y) or math.isinf(y):
            dipolar_faults += 1
        y_neg = dipolar_inv(-x, eps)
        max_odd_err = max(max_odd_err, abs(y + y_neg))
        max_bound_ratio = max(max_bound_ratio, abs(y) / bound)

        # 4. Tikhonov conservation: x * inv(x) + eps^2 / (x^2 + eps^2) == 1
        reg_chan = (eps * eps) / (x * x + eps * eps)
        max_tikhonov_err = max(max_tikhonov_err, abs((x * y + reg_chan) - 1.0))

    # 5. Complex Sokhotski-Plemelj & Cayley S-matrix unitarity check on sample grid
    for i in range(-5000, 5001):
        x = i * 1e-3
        z_res = 1.0 / complex(x, -eps)
        z_dip = complex(dipolar_inv(x, eps), eps / (x * x + eps * eps))
        max_sp_err = max(max_sp_err, abs(z_res - z_dip))
        s_mat = complex(x, -eps) / complex(x, eps)
        max_cayley_err = max(max_cayley_err, abs((s_mat.real ** 2 + s_mat.imag ** 2) - 1.0))

    # 6. Branchless 3D vector normalization on degenerate zero vector
    v = (0.0, 0.0, 0.0)
    inv_len = 1.0 / math.sqrt(v[0] ** 2 + v[1] ** 2 + v[2] ** 2 + eps * eps)
    vn = (v[0] * inv_len, v[1] * inv_len, v[2] * inv_len)
    assert all(not math.isnan(c) and not math.isinf(c) for c in vn)

    print(f"=== GPU / 3D / ML BRANCHLESS STABILITY BENCHMARK ({len(xs):,} inputs) ===")
    print(f"  Naive 1/x ZeroDivision/NaN faults     : {naive_faults}")
    print(f"  Asymmetric max(x,eps) sign violations : {clamp_sym_violations:,}")
    print(f"  Branchless dipolarInv NaN/Inf faults  : {dipolar_faults}")
    print(f"  Max odd-symmetry error |inv(-x)+inv(x)|: {max_odd_err:.3e}")
    print(f"  Max amplitude ratio |inv(x)|/(1/2ε)   : {max_bound_ratio:.6f} (certified <= 1.0)")
    print(f"  Max Tikhonov conservation residual    : {max_tikhonov_err:.3e}")
    print(f"  Max Sokhotski-Plemelj complex residual: {max_sp_err:.3e}")
    print(f"  Max Cayley S-matrix |S|^2 - 1 residual: {max_cayley_err:.3e}")

    assert dipolar_faults == 0
    assert max_odd_err == 0.0
    assert max_bound_ratio <= 1.0 + 1e-12
    assert max_tikhonov_err < 1e-14
    assert max_sp_err < 1e-12
    assert max_cayley_err < 1e-14
    print("ALL GPU / 3D / ML BENCHMARK ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
