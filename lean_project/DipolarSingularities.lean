import DipolarSingularities.SplitComplexAndNullCone
import DipolarSingularities.DivisionByZeroAndProjectivePole
import DipolarSingularities.ZeroOverZeroAndPhaseRotor
import DipolarSingularities.InfinityMinusInfinityCancellation
import DipolarSingularities.ExponentialIndeterminaciesAndPhaseCurvature
import DipolarSingularities.PowerIndeterminaciesZeroZeroOneInf
import DipolarSingularities.LogarithmicSingularityAndUVCutoff
import DipolarSingularities.CliffordTorusLiftAndMasterSynthesis
import DipolarSingularities.TrigonometricPolesAndSincSingularity
import DipolarSingularities.MatrixInverseTikhonovAndDirectImplications
import DipolarSingularities.TranscendentalPolesAndEssentialExp
import DipolarSingularities.HyperbolicPolesAndUniversalityLimits
import DipolarSingularities.HigherOrderTikhonovAndDipolarDerivative
import DipolarSingularities.DiracDeltaSchwarzschildAndZetaPole

import DipolarSingularities.SokhotskiPlemeljAndResolventIdentity
import DipolarSingularities.CauchyRiemannHarmonicAndCayleyUnitarity

/-- info: 'DipolarSingularities.SplitComplex.hNorm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.SplitComplex.hNorm_mul

/-- info: 'DipolarSingularities.dipolarInv_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolarInv_abs_le

/-- info: 'DipolarSingularities.rotorReg_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.rotorReg_zero

/-- info: 'DipolarSingularities.discrete_dipolar_neutrality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.discrete_dipolar_neutrality

/-- info: 'DipolarSingularities.mul_dipolarInv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.mul_dipolarInv_bounds

/-- info: 'DipolarSingularities.directional_power_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.directional_power_fiber

/-- info: 'DipolarSingularities.uv_phase_cutoff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.uv_phase_cutoff_bound

/-- info: 'DipolarSingularities.dipolar_regularization_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolar_regularization_synthesis

/-- info: 'DipolarSingularities.dipolarTan_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolarTan_abs_le

/-- info: 'DipolarSingularities.dipolar_spectral_energy_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolar_spectral_energy_conservation

/-- info: 'DipolarSingularities.dipolarExpInv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolarExpInv_bounds

/-- info: 'DipolarSingularities.zero_mul_inv_cannot_equal_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.zero_mul_inv_cannot_equal_one

/-- info: 'DipolarSingularities.tikhonov_third_order_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.tikhonov_third_order_conservation

/-- info: 'DipolarSingularities.dipolarZetaPole_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.dipolarZetaPole_abs_le

/-- info: 'DipolarSingularities.sokhotski_plemelj_causal_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.sokhotski_plemelj_causal_resolvent

/-- info: 'DipolarSingularities.hasDerivAt_dipolarLog_eq_dipolarInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.hasDerivAt_dipolarLog_eq_dipolarInv

/-- info: 'DipolarSingularities.tikhonov_all_order_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DipolarSingularities.tikhonov_all_order_conservation

/--
info: 'DipolarSingularities.dipolar_complete_differential_integral_hierarchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.dipolar_complete_differential_integral_hierarchy

/--
info: 'DipolarSingularities.hyperDipolarInv_superconvergence_and_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.hyperDipolarInv_superconvergence_and_bounds

/--
info: 'DipolarSingularities.hasDerivAt_hyperDipolarInv_origin_stiffness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.hasDerivAt_hyperDipolarInv_origin_stiffness

/--
info: 'DipolarSingularities.universal_regularizer_accuracy_stiffness_uncertainty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.universal_regularizer_accuracy_stiffness_uncertainty

/--
info: 'DipolarSingularities.hyperDipolarInv_sublinear_energy_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.hyperDipolarInv_sublinear_energy_ceiling

/--
info: 'DipolarSingularities.hyperDipolarInv2_exact_sharp_constant_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DipolarSingularities.hyperDipolarInv2_exact_sharp_constant_iff
