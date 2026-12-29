module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public section

/-! The square-root quotient is stationary when its arguments are proportional.
The original matching equations admit such choices, but the printed prefactor divides by zero. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, List.head!])

/-- Retain the printed matching equations and the original result. -/
def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with
    id := rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:1"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
      .int (.var "n"), .gt (.var "n") (.int 0)] }

def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- The literal prefactor is undefined near `x = 1` although the source is regular. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.heads .real := by
  let r := rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.heads])
  refine (not_holdsOnDomain_of_substitution_result_undefined (r := r) (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (D := DefinedWithPowers _ _) (C := ConditionHoldsWithPowers _ _) rfl ?_ env 1 ?_ ?_ ?_) HH
  · intro i hi
    simp [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution] at hi
    subst i
    rfl
  · real_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
    all_goals exact ⟨1, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    have hw : 0 < 1 + v := by positivity
    have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by positivity
    real_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv0, hv0.ne', hw, hw.ne', hq, Real.sqrt_ne_zero'.mpr hw, Real.sqrt_ne_zero'.mpr hv0]
  · intro Φ
    real_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]

/-- The literal prefactor is undefined near `x = 1` although the source is regular. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.heads .complex := by
  let r := rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted
  let env : String → ℂ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted.heads])
  refine (not_holdsOnDomain_of_substitution_result_undefined (r := r) (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (D := HasValueOffCuts _ _ .complex r.varyingVariables) (C := ConditionHoldsWithPrincipalValues _ _ .complex) rfl ?_ env 1 ?_ ?_ ?_) HH.2.2
  · intro i hi
    simp [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution] at hi
    subst i
    rfl
  · complex_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
    all_goals exact ⟨1, by norm_num⟩
  · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hc : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
    have hw : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff] : 1 + (1 : ℂ) ∈ Complex.slitPlane))
    filter_upwards [hv, hw] with v hv hw
    have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by
      rw [show 1 + 2 * v + v ^ 2 = (1 + v) ^ 2 by ring]
      exact pow_ne_zero _ (Complex.slitPlane_ne_zero hw)
    complex_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv, hw, hq, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hw), complex_sqrt_one]
  · intro Φ
    complex_defined [r, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]

/-- Retain the printed matching equations and the original result. -/
def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution with
    id := rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:2"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
      .int (.var "n"), .gt (.var "n") (.int 0)] }

def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- The literal prefactor is undefined near `x = 1` although the source is regular. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.heads .real := by
  let r := rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "A" then 0 else 1
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.heads])
  refine (not_holdsOnDomain_of_substitution_result_undefined (r := r) (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (D := DefinedWithPowers _ _) (C := ConditionHoldsWithPowers _ _) rfl ?_ env 1 ?_ ?_ ?_) HH
  · intro i hi
    simp [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution] at hi
    subst i
    rfl
  · real_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
    all_goals exact ⟨1, by norm_num⟩
  · apply eventually_near_one_of_half_lt_lt_two
    intro v hv _
    have hv0 : 0 < v := lt_trans (by norm_num) hv
    have hw : 0 < 1 + v := by positivity
    have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by positivity
    real_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv0, hv0.ne', hw, hw.ne', hq, Real.sqrt_ne_zero'.mpr hw, Real.sqrt_ne_zero'.mpr hv0]
  · intro Φ
    real_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]

/-- The literal prefactor is undefined near `x = 1` although the source is regular. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.heads .complex := by
  let r := rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted
  let env : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "A" then 0 else 1
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  intro H
  have HH := H.2 E (by simp [HeadInterpretation.Admits, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted.heads])
  refine (not_holdsOnDomain_of_substitution_result_undefined (r := r) (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (D := HasValueOffCuts _ _ .complex r.varyingVariables) (C := ConditionHoldsWithPrincipalValues _ _ .complex) rfl ?_ env 1 ?_ ?_ ?_) HH.2.2
  · intro i hi
    simp [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution] at hi
    subst i
    rfl
  · complex_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
    all_goals exact ⟨1, by norm_num⟩
  · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hc : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
    have hw : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff] : 1 + (1 : ℂ) ∈ Complex.slitPlane))
    filter_upwards [hv, hw] with v hv hw
    have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by
      rw [show 1 + 2 * v + v ^ 2 = (1 + v) ^ 2 by ring]
      exact pow_ne_zero _ (Complex.slitPlane_ne_zero hw)
    complex_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv, hw, hq, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hv), complex_sqrt_one]
  · intro Φ
    complex_defined [r, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]

end OSR.Rubi
