module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.NormalizedWeightedBinomialReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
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

-- The witness sets every coefficient to one. The numerator order is
-- one half, so the written nonintegrality selector is satisfied. The
-- reciprocal and numerator power are both defined on a positive
-- neighborhood of one; the negative constant radicand is only in the
-- printed residual. The two replacement formulas use only the
-- nonvanishing denominator of the source and an actual coefficient.
private noncomputable def env (fractional : Bool) (s : String) : ℝ :=
  if s = "n2" then 2 else if fractional && s = "q" then 1/2 else 1

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, env, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update, z, add, mul] $loc)

/-- Test the literal result and residuals under the published selectors. -/
def rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
    conditions := [nonaligned, noninteger] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
    conditions := condition true
    result := result true
    integrals := integrals (.pow (D squared) (V "q")) quartic true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
    conditions := condition false
    result := result false
    integrals := integrals (.pow (D squared) (V "q")) quartic false }

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (.pow (D squared) (V "q")) quartic true)

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (.pow (D squared) (V "q")) quartic false)

private theorem source_chart_0 : (CoverageReading.real .none).SourceAt rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted (env true) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> read_chart [env] at ⊢
    exact fun k hk => not_intCast_of_not_dvd (x := (1 : ℝ) / 2) 1 2 (by norm_num) (by norm_num) ⟨k, hk⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted) rfl (env true) 1
    source_chart_0.1 source_chart_0.2 (rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted, rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithNormalizedReciprocal, rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env true, 1, by simp [HeadInterpretation.Admits], source_chart_0⟩

end OSR.Rubi
