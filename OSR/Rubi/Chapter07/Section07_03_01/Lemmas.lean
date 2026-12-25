module

public import OSR.FractionalPower.Semantics
import OSR.FractionalPower.InverseFunctions

@[expose] public section
noncomputable section

/-! # Section 7.3.1: `artanh` as logarithms, and powers of `1 / x` -/

namespace OSR.Rubi.Section07_03_01

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `a + b arctanh u` in the logarithmic form of the rules. -/
theorem arctanh_eq_half_log_difference_affine {a b u : ℝ} (h : FieldInterpretation.real.fnDefined .arctanh u) :
    a + b * FieldInterpretation.real.ln (1 + u) * 2⁻¹ + -(b * FieldInterpretation.real.ln (1 + -u) * 2⁻¹) =
      a + b * FieldInterpretation.real.fn .arctanh u := by
  rw [(InverseFunctionValueLaws.real.arctanh_ln u h).2.2]
  ring

/-- `x^(-k) c⁻¹ = (c x^k)⁻¹` for an integer `k`. -/
theorem pow_neg_intCast_mul_inv {x c : ℝ} (k : ℤ) :
    PowerExtension.real.pow x (-(k : ℝ)) * c⁻¹ = (c * PowerExtension.real.pow x k)⁻¹ := by
  change x ^ (-(k : ℝ)) * c⁻¹ = (c * x ^ (k : ℝ))⁻¹
  rw [show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast, Real.rpow_intCast,
    zpow_neg, mul_inv, mul_comm]

end

end OSR.Rubi.Section07_03_01
