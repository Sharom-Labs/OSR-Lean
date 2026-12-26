module

public import OSR.Core.Rule
public import OSR.Interp
import OSR.Core.Calculus
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 6.7.8: sinh and cosh of a logarithm on another branch, and the condition that the branch doesn't matter. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Standard OSR integer membership, applied to the coefficient of the logarithm. -/
def Section06_07_08.conditionLogarithmRateBTimesDIsInteger : Condition := .int (.app2 .mul (.var "b") (.var "d"))

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def Section06_07_08.assignmentWithNegatedC (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (-1)
  else if s = "c" then -env "c" else env s

/-- Integer frequency cancels the jump when the logarithm is read using the opposite ray. -/
theorem Section06_07_08.sinh_and_cosh_of_log_branch_shift (a b d w : ℂ) (j : ℤ) (hj : b*d = (j : ℂ)) (hw : w ≠ 0) :
    FieldInterpretation.complex.fn .sinh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      FieldInterpretation.complex.fn .sinh (d*(a+b*Complex.log w)) ∧
    FieldInterpretation.complex.fn .cosh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      FieldInterpretation.complex.fn .cosh (d*(a+b*Complex.log w)) := by
  have he :
      Complex.exp (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
        Complex.exp (d*(a+b*Complex.log w)) := by
    have old : d*(a+b*Complex.log w) = d*a + (j:ℂ)*Complex.log w := by rw [← hj]; ring
    have new : d*((a+b*Complex.log (-1))+b*Complex.log (-w)) =
        d*a + ((j:ℂ)*Complex.log (-1)+(j:ℂ)*Complex.log (-w)) := by rw [← hj]; ring
    rw [new, old, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_log (by norm_num : (-1:ℂ) ≠ 0), Complex.exp_log (neg_ne_zero.mpr hw),
      Complex.exp_log hw, ← mul_zpow, neg_one_mul, neg_neg]
  change Complex.sinh _ = Complex.sinh _ ∧ Complex.cosh _ = Complex.cosh _
  simp only [Complex.sinh, Complex.cosh, Complex.exp_neg, he, and_self]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_08.complex_sinh_inv_two_mul_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

end

end OSR.Rubi
