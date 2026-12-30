module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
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
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, complex_sqrt_four,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- Restore only the original selection tests, keeping the written expressions. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted : CalculusRule :=
  { rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction with
    id := rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)] }

/-- The written reduction needs no additional heads. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads : List HeadSemantics := []

/-- The printed residual is undefined at a regular source point. -/
theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted_not_holds_real :
    ¬ rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads .real := by
  let r := rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else 1
  let E : HeadInterpretation ℝ := .none
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads])
  refine (not_holdsOnDomain_of_reduction_residual_undefined (r := r)
    (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    (D := DefinedWithPowers _ _) (C := ConditionHoldsWithPowers _ _)
    rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_) HH
  · real_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [euler_sample_real (1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : 0 < 3 + v + Real.sqrt (1 + 2 * v + v ^ 2) := by simpa using hY
    real_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env, E, Function.update, hV, hQ, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff, hY']
  · real_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff, euler_witness_sqrt_four_real, List.head!]

/-- The printed residual is undefined at a regular source point. -/
theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted_not_holds_complex :
    ¬ rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads .complex := by
  let r := rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else 1
  let E : HeadInterpretation ℂ := .none
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads])
  refine (not_holdsOnDomain_of_reduction_residual_undefined_on (r := r)
    (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E)
    (D := HasValueOffCuts _ _ .complex r.varyingVariables) (C := ConditionHoldsWithPrincipalValues _ _ .complex)
    rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_) HH.2.2
  · complex_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env]
  · filter_upwards [euler_sample_complex (1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : (3 + v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hY))
    complex_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env, Function.update, hV, hQ, hY', Complex.slitPlane_ne_zero hY']
  · complex_defined [r, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, env, euler_witness_sqrt_four_real, List.head!]

/-- Restore only the original selection tests, keeping the written expressions. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted : CalculusRule :=
  { rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction with
    id := rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "m") (.int (-1)), .int (.app2 .mul (.int 2) (.var "m"))] }

/-- The written reduction needs no additional heads. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads : List HeadSemantics := []

/-- The printed residual is undefined at a regular source point. -/
theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted_not_holds_real :
    ¬ rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads .real := by
  let r := rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted
  let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else 1
  let E : HeadInterpretation ℝ := .none
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads])
  refine (not_holdsOnDomain_of_reduction_residual_undefined (r := r)
    (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    (D := DefinedWithPowers _ _) (C := ConditionHoldsWithPowers _ _)
    rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_) HH
  · real_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [euler_sample_real (1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : 0 < 3 + v + Real.sqrt (1 + 2 * v + v ^ 2) := by simpa using hY
    real_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env, E, Function.update, hV, hQ, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff, hY']
  · real_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, intValue?_eq_some_iff, euler_witness_sqrt_four_real, List.head!]

/-- The printed residual is undefined at a regular source point. -/
theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted_not_holds_complex :
    ¬ rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads .complex := by
  let r := rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted
  let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else 1
  let E : HeadInterpretation ℂ := .none
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.heads])
  refine (not_holdsOnDomain_of_reduction_residual_undefined_on (r := r)
    (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E)
    (D := HasValueOffCuts _ _ .complex r.varyingVariables) (C := ConditionHoldsWithPrincipalValues _ _ .complex)
    rfl env 1 ?_ ?_ (r.integrals.head!) (List.mem_cons_self ..) ?_) HH.2.2
  · complex_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env]
  · filter_upwards [euler_sample_complex (1) (by norm_num)] with v ⟨hV, hQ, hY⟩
    have hY' : (3 + v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hY))
    complex_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env, Function.update, hV, hQ, hY', Complex.slitPlane_ne_zero hY']
  · complex_defined [r, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, env, euler_witness_sqrt_four_real, List.head!]

end OSR.Rubi
