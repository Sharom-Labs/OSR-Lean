module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import Mathlib.Data.String.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.RepeatedEulerWitness
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! For the repeated quadratic `(1+x)²`, the printed residual has a pole on a regular
source neighborhood. The substitution chart reaches the pole along a stationary coordinate;
the logarithm chart reaches it along a moving one. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_four,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- Restore only the original selection tests, keeping the written expressions. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution with
    id := rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:16"
    conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .int (.var "p")] }

/-- The printed residual is undefined at a regular source point. -/
theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_
  · real_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [euler_sample_real (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : 0 < 3 + -v + Real.sqrt (1 + 2 * v + v ^ 2) := by simpa using hY
    have hZ : 0 < 1 + 2 * (3 + -v + Real.sqrt (1 + 2 * v + v ^ 2)) := by linarith
    real_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, Function.update, hV, hQ, FieldInterpretation.real, intValue?_eq_some_iff, hY', hZ]
  · real_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, intValue?_eq_some_iff, euler_witness_sqrt_four_real, List.head!]

/-- The printed residual is undefined at a regular source point. -/
theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_
  · complex_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env]
  · filter_upwards [euler_sample_complex (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : (3 + -v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hY))
    have hZ : 1 + 2 * (3 + -v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at ⊢
      have hp : 0 < (3 + -v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)).re := by simpa using hY
      simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat] at hp ⊢
      linarith
    complex_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, Function.update, hV, hQ, hY', Complex.slitPlane_ne_zero hY', hZ]
  · complex_defined [r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, euler_witness_sqrt_four_real, List.head!]

/-- Restore only the original selection tests, keeping the written expressions. -/
def rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution with
    id := rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:21"
    conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0), .int (.app2 .mul (.int 2) (.var "m")), .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0))] }

/-- The printed residual is undefined at a regular source point. -/
theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_
  · real_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [euler_sample_real (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : 0 < 3 + -v + Real.sqrt (1 + 2 * v + v ^ 2) := by simpa using hY
    real_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, Function.update, hV, hQ, FieldInterpretation.real, intValue?_eq_some_iff, hY']
  · real_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, intValue?_eq_some_iff, euler_witness_sqrt_four_real, List.head!]

/-- The printed residual is undefined at a regular source point. -/
theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
  let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_
  · complex_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env]
  · filter_upwards [euler_sample_complex (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : (3 + -v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hY))
    complex_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, Function.update, hV, hQ, hY', Complex.slitPlane_ne_zero hY']
  · complex_defined [r, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, euler_witness_sqrt_four_real, List.head!]

end OSR.Rubi
