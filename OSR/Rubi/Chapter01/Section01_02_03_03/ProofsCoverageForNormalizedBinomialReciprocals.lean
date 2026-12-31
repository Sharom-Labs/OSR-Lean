module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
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
def rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:33"
    conditions := [doubled, nonaligned, noninteger] }

/-- Extract the nonzero intercept and leave the unit-intercept reciprocal. -/
def rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithNormalizedReciprocal : CalculusRule :=
  { rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithNormalizedReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:33"
    conditions := condition true
    result := result true
    integrals := integrals (.pow (D Y) (V "q")) Y2 true }

/-- Extract the nonzero leading coefficient when the written intercept is zero. -/
def rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithMonomialReciprocal : CalculusRule :=
  { rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithMonomialReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:33"
    conditions := condition false
    result := result false
    integrals := integrals (.pow (D Y) (V "q")) Y2 false }

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithNormalizedReciprocal_holds_real : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithNormalizedReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (.pow (D Y) (V "q")) Y2 true)

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithMonomialReciprocal_holds_real : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithMonomialReciprocal.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (.pow (D Y) (V "q")) Y2 false)

private theorem source_chart_3 : (CoverageReading.real .none).SourceAt rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted (env true) 1 := by
  constructor
  · intro condition h
    simp only [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl <;> read_chart [env] at ⊢
    exact fun k hk => not_intCast_of_not_dvd (x := (1 : ℝ) / 2) 1 2 (by norm_num) (by norm_num) ⟨k, hk⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, hv, hv.ne', show 0 < 1+v by positivity,
      show 0 < 1+v^2 by positivity, show 0 < 1+v^4 by positivity] at ⊢

/-- The source exists near `1`, but the real residual takes the square root of `-1`. -/
theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted) rfl (env true) 1
    source_chart_3.1 source_chart_3.2 (rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, List.head!] at ⊢

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithNormalizedReciprocal, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithMonomialReciprocal] .real :=
  covered_real rfl rfl ⟨rfl, rfl⟩ ⟨.none, env true, 1, by simp [HeadInterpretation.Admits], source_chart_3⟩

end OSR.Rubi
