module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-!
# The constant quadratic root in partial fractions

For the real rule a negative constant radicand leaves the source defined
but both residuals undefined. The complex rule has no analogous restriction:
a constant principal square root is defined on the negative real axis too.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- At unit coefficients and `x = 1`, the residual asks for the real root of `-1`;
the integrand instead uses two positive roots and a nonzero quadratic. -/
theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion_not_holds_real :
    ¬ rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ r.integrals[0]! ?_ ?_
  · real_defined [r, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion, env]
  · filter_upwards [real_bases_near_one 2] with v ⟨hv, hQ, _⟩
    have hL : 0 < 1 + v := by positivity
    have hs := (Real.sqrt_pos.2 hL).ne'
    real_defined [r, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion, env, Function.update,
      FieldInterpretation.real, intValue?_eq_some_iff, hv.le, hL.le, hs, hQ.ne']
  · simp [r, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion]
  · real_defined [r, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion, env, Function.update]

/-- On the written source pattern, `a` and `b` are nonzero, so the constant
principal root is nonzero without adding a condition. -/
theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion_holds_complex :
    rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := by
  intro env hcs t hF
  have h := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients_holds_complex
  refine h env ?_ t hF
  intro c hc
  have ha : env "a" ≠ 0 := by
    simpa only [evalWithPowers, Int.cast_zero] using (hcs (.ne (.var "a") (.int 0)) (by
    simp [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion])).2.2
  have hb : env "b" ≠ 0 := by
    simpa only [evalWithPowers, Int.cast_zero] using (hcs (.ne (.var "b") (.int 0)) (by
    simp [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion])).2.2
  simp only [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  any_goals solve
    | apply hcs
      simp [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansion]
  have hroot : ComplexFunctions.sqrt (-(env "a" * (env "b")⁻¹)) ≠ 0 := by
    rw [ne_eq, complex_sqrt_eq_zero]
    exact neg_ne_zero.2 (mul_ne_zero ha (inv_ne_zero hb))
  complex_defined [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients,
    hb, hroot, intValue?_eq_some_iff]

end OSR.Rubi
