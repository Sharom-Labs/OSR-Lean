module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Toolkit.NormalizedWeightedBinomialReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Weighted reciprocal binomials without constant root divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.NormalizedWeightedBinomialReciprocal

local notation "X" => Expr.var "x"
local notation "V" => Expr.var
local notation "squared" => Expr.pow X (z 2)
local notation "quartic" => Expr.pow X (z 4)
local notation "Y" => Expr.pow X (V "n")
local notation "Y2" => Expr.pow X (V "n2")
local notation "D" => fun y => add (V "d") (mul (V "e") y)
local notation "scaled" => Expr.pow (mul (V "f") X) (V "m")
local notation "nonaligned" => Condition.ne (add (mul (V "c") (Expr.pow (V "d") (z 2)))
  (mul (V "a") (Expr.pow (V "e") (z 2)))) (z 0)
local notation "noninteger" => Condition.nint (V "q")
local notation "doubled" => Condition.eq (V "n2") (mul (z 2) (V "n"))

private noncomputable def env (fractional : Bool) (s : String) : ℝ :=
  if s = "n2" then 2 else if fractional && s = "q" then 1/2 else 1

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, env, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update, z, add, mul] $loc)

/-- Test the literal result and residuals under the published selectors. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:40"
    conditions := [] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:40"
    conditions := condition true
    result := result true
    integrals := integrals (mul scaled (D squared)) quartic true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:40"
    conditions := condition false
    result := result false
    integrals := integrals (mul scaled (D squared)) quartic false }

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (D squared)) quartic true)

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (D squared)) quartic false)

private theorem source_chart_1 : (CoverageReading.real .none).SourceAt rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted (env false) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted) rfl (env false) 1
    source_chart_1.1 source_chart_1.2 (rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithNormalizedReciprocal, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env false, 1, by simp [HeadInterpretation.Admits], source_chart_1⟩

/-- Test the literal result and residuals under the published selectors. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:60"
    conditions := [] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:60"
    conditions := condition true
    result := result true
    integrals := integrals (mul scaled (.pow (D squared) (V "q"))) quartic true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:60"
    conditions := condition false
    result := result false
    integrals := integrals (mul scaled (.pow (D squared) (V "q"))) quartic false }

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (.pow (D squared) (V "q"))) quartic true)

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (.pow (D squared) (V "q"))) quartic false)

private theorem source_chart_2 : (CoverageReading.real .none).SourceAt rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted (env false) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted) rfl (env false) 1
    source_chart_2.1 source_chart_2.2 (rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal, rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env false, 1, by simp [HeadInterpretation.Admits], source_chart_2⟩

end OSR.Rubi
