module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Concrete mathematical counterexamples, not yet exported as OSR rules. -/

namespace OSR.LinearAlgebraPilot

open Matrix

def identityMatrixTwoByTwo : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]

theorem det_add_ne_det_add_det :
    Matrix.det (identityMatrixTwoByTwo + identityMatrixTwoByTwo) ≠ Matrix.det identityMatrixTwoByTwo + Matrix.det identityMatrixTwoByTwo := by
  norm_num [identityMatrixTwoByTwo, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply]

theorem det_two_smul_ne_two_mul_det :
    Matrix.det (2 • identityMatrixTwoByTwo) ≠ 2 * Matrix.det identityMatrixTwoByTwo := by
  norm_num [identityMatrixTwoByTwo, Matrix.det_fin_two, Matrix.smul_apply]

theorem trace_mul_ne_trace_mul_trace :
    Matrix.trace (identityMatrixTwoByTwo * identityMatrixTwoByTwo) ≠ Matrix.trace identityMatrixTwoByTwo * Matrix.trace identityMatrixTwoByTwo := by
  norm_num [identityMatrixTwoByTwo, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

def upperNilpotentMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
def lowerNilpotentMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

theorem add_mul_self_ne_commuting_expansion :
    (upperNilpotentMatrix + lowerNilpotentMatrix) * (upperNilpotentMatrix + lowerNilpotentMatrix) ≠
      upperNilpotentMatrix * upperNilpotentMatrix + 2 • (upperNilpotentMatrix * lowerNilpotentMatrix) + lowerNilpotentMatrix * lowerNilpotentMatrix := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [upperNilpotentMatrix, lowerNilpotentMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00

def upperUnitriangularMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
def lowerUnitriangularMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]

theorem isUnit_det_upperUnitriangularMatrix_and_lowerUnitriangularMatrix :
    IsUnit upperUnitriangularMatrix.det ∧ IsUnit lowerUnitriangularMatrix.det := by
  norm_num [upperUnitriangularMatrix, lowerUnitriangularMatrix, Matrix.det_fin_two, isUnit_iff_ne_zero]

theorem inv_mul_ne_inv_mul_inv :
    (upperUnitriangularMatrix * lowerUnitriangularMatrix)⁻¹ ≠ upperUnitriangularMatrix⁻¹ * lowerUnitriangularMatrix⁻¹ := by
  rw [Matrix.mul_inv_rev]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [upperUnitriangularMatrix, lowerUnitriangularMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv] at h00

end OSR.LinearAlgebraPilot
