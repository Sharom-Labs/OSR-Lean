module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRule020OneOverSqrtQuadraticSubstitution
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# The printed reductions at a repeated root of the quadratic

At the sample quadratic `1 + 2 x + x²`, the integrand is regular near `0`.
The recurrence divides by the discriminant, and the substitution takes the
source to a pole of the residual.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- At a repeated root the denominator in the real recurrence is identically zero. -/
theorem rubi01_02_01_01Rule017QuadraticPowerReduction_not_holds_real :
    ¬ rubi01_02_01_01Rule017QuadraticPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_02_01_01Rule017QuadraticPowerReduction
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_01Rule017QuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [sample_real] with v hv
    real_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env, Function.update, hv]
  · intro Φ
    real_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At a repeated root the denominator in the complex recurrence is identically zero. -/
theorem rubi01_02_01_01Rule017QuadraticPowerReduction_not_holds_complex :
    ¬ rubi01_02_01_01Rule017QuadraticPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_01Rule017QuadraticPowerReduction
  let env : String → ℂ := fun s => if s = "b" then 2 else if s = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_01Rule017QuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env]
  · filter_upwards [sample_complex] with v hv
    complex_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env, hv, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_01Rule017QuadraticPowerReduction, env]

/-- The complex source near zero is regular, but its substitution sends zero to the pole at two. -/
theorem rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution_not_holds_complex :
    ¬ rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution
  let env : String → ℂ := fun s => if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 0 ?_ ?_ (r.integrals.head!) ?_ ?_
  · complex_defined [r, rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, env]
  · filter_upwards [sample_complex] with v hv
    have hn := complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hv)
    complex_defined [r, rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, env, hv, hn]
  · exact List.mem_cons_self ..
  · complex_defined [r, rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, env]

/-- When a repeated-root quadratic opens downward its real reciprocal square root has no source
neighborhood. Retain the printed substitution on every other case of the widened guard. -/
def rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined : CalculusRule :=
  { rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution with
    id := rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution.id ++ "WhenDefined"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:20"
    conditions := [.or (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)) (.gt (.int 0) (.var "c"))] }

/-- The real substitution is valid with the discriminant test waived for `c < 0`. -/
theorem rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined_holds_real :
    rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined.HoldsForAllExponents .real := by
  intro env hc t ht
  let a := env "a"
  let b := env "b"
  let c := env "c"
  have hTest : b ^ 2 + -(4 * a * c) ≠ 0 ∨ c < 0 := by
    simpa [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, real_pow_two_and_pow_neg_one_and_pow_one, real_lt, a, b, c] using hc
  by_cases hn : b ^ 2 + -(4 * a * c) = 0
  · exfalso
    have hneg := hTest.resolve_left (not_not_intro hn)
    have hq : 0 ≤ a + b * t + c * t ^ 2 := by
      have hh := ht.self_of_nhds
      exact (real_rootDefined_iff _).1 (by
        simpa [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined, rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, evalWithPowers, Function.update, real_pow_two_and_pow_neg_one_and_pow_one, a, b, c] using hh.2.1.2.2)
    have hP : 4 * c * (a + b * t + c * t ^ 2) = (b + 2 * c * t) ^ 2 := by
      linear_combination -hn
    have hz : a + b * t + c * t ^ 2 = 0 := by
      by_contra h0
      exact (not_lt_of_ge (sq_nonneg (b + 2 * c * t))) (hP ▸ mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hq (Ne.symm h0)))
    have hh := ht.self_of_nhds
    simpa [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionWhenDefined, rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, evalWithPowers, Function.update, real_pow_two_and_pow_neg_one_and_pow_one, a, b, c,
      hz, real_root_zero, real_powDefined_iff] using hh.2.2.2
  · apply rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionNondegenerate_holds_real env _ t ht
    simpa [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitutionNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, real_pow_two_and_pow_neg_one_and_pow_one, a, b, c]

end OSR.Rubi
