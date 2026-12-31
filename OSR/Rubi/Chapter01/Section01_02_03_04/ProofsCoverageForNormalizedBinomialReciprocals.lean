module

public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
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
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansion with
    id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:44"
    conditions := [doubled, .int (V "n"), .gt (V "n") (z 0)] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:44"
    conditions := condition true
    result := result true
    integrals := integrals (mul scaled (D Y)) Y2 true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:44"
    conditions := condition false
    result := result false
    integrals := integrals (mul scaled (D Y)) Y2 false }

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (D Y)) Y2 true)

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (D Y)) Y2 false)

private theorem source_chart_4 : (CoverageReading.real .none).SourceAt rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted (env false) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_chart [env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted) rfl (env false) 1
    source_chart_4.1 source_chart_4.2 (rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithNormalizedReciprocal, rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env false, 1, by simp [HeadInterpretation.Admits], source_chart_4⟩

/-- Test the literal result and residuals under the published selectors. -/
def rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:120"
    conditions := [doubled] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:120"
    conditions := condition true
    result := result true
    integrals := integrals (mul scaled (.pow (D Y) (V "q"))) Y2 true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:120"
    conditions := condition false
    result := result false
    integrals := integrals (mul scaled (.pow (D Y) (V "q"))) Y2 false }

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (.pow (D Y) (V "q"))) Y2 true)

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (mul scaled (.pow (D Y) (V "q"))) Y2 false)

private theorem source_chart_5 : (CoverageReading.real .none).SourceAt rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted (env false) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl; read_chart [env] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted) rfl (env false) 1
    source_chart_5.1 source_chart_5.2 (rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithNormalizedReciprocal, rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env false, 1, by simp [HeadInterpretation.Admits], source_chart_5⟩

end OSR.Rubi
