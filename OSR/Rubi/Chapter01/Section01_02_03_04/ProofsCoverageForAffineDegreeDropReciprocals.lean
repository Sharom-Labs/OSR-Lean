module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsCoverageByCompletingTheSquare
public import OSR.Toolkit.AffineDegreeDropReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The completed square and the actual affine degree

The nonzero discriminant is still compatible with the vanishing of the
quadratic coefficient in the reciprocal coordinate. The affine case
normalizes by its slope; neither case edits the source integrand.

Only the genuine squared-coordinate chart uses the written doubling
of the symbolic exponents. The affine chart uses the original lower
power without combining or shifting principal powers.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

open OSR.Toolkit.CompletedSquareReciprocal
open OSR.Toolkit.AffineDegreeDropReciprocal (hasDiscriminant tests normalized lower covers_real)

local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local notation "scaled" => Expr.pow (Expr.var "f" *ₑ Expr.var "x") (Expr.var "m")

private def witness (s : String) : ℝ :=
  if s = "n2" then 2 else 1

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, witness, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update,
    hasDiscriminant, AffineDegreeDropReciprocal.discriminant, doubleOrder, a, b, c] $loc)

/-- The written selectors do not add nonzero coefficient tests. -/
def rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:119"
    conditions := [hasDiscriminant, doubleOrder] }

/-- When the leading coefficient vanishes, normalize the affine denominator by its slope. -/
def rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByAffineDegreeDrop : CalculusRule :=
  { rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten with
    id := "integration.rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByAffineDegreeDrop"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:119"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (scaled *ₑ Expr.pow CompletedSquare03_04.binomial (.var "q")) *ₑ normalized sparseY)] }

theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByAffineDegreeDrop_holds_real : rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real (scaled *ₑ Expr.pow CompletedSquare03_04.binomial (.var "q")) sparseY sparseY₂)

/-- A witness for the literal source domain. Every displayed coefficient
is one, so `b²-4ac=-3` and the source denominator is positive on a
positive neighborhood of one. That neighborhood also supplies the
real source power, regardless of the constant root in the residual.
The domain witness is shared by the counterexample and the coverage
statement, rather than relying on the nonempty variant domain. -/
private theorem written_sample : (CoverageReading.real .none).SourceAt rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_chart [witness] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, hv, hv.ne',
      show 0 < 1+v by positivity, show 0 < 1+v+v^2 by positivity] at ⊢

/-- On the written range the first residual can take the real square root of −3. -/
theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten_not_holds_real : ¬ rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten) rfl witness 1
    written_sample.1 written_sample.2 (rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsPrinted, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansion, List.head!] at ⊢

/-- The genuine completed square and the affine case cover the written source.
For the genuine chart the nonzero quadratic coefficient is enough,
together with the original order relation if the exponent is symbolic.
In the affine chart, the written nonzero discriminant guarantees the
nonzero slope needed for normalization. No witness is used to justify
this implication at arbitrary source points. -/
theorem rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten_covered_by_variants_real :
    rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByAffineDegreeDrop] .real :=
  covers_real (by simp [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten]) (by
    intro q h
    simp [rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionByCompletingTheSquare, sparseTests, rubi01_02_03_04UnreleasedRule119XPowerTimesBinomialPowerOverTrinomialExpansionAsWritten] at h ⊢
    exact h.imp_right Or.inr) rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], written_sample⟩

end OSR.Rubi
