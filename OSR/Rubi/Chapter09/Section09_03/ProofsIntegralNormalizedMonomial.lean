module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules003To046
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # An integral power of a normalized power sum with a free multiplier -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral `m` the normalized power no longer needs a slit test. -/
def rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "m"), .int (.fn "k" (.args [(.var "m")]))]
    offCutComplex := [] }

noncomputable def rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads

theorem rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, by decide⟩ fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting] at hF ⊢
  obtain ⟨hm, hkDef, k, hk⟩ := hc
  obtain ⟨hU, ⟨hr, hs⟩, hv⟩ := hF
  obtain ⟨hd, es⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  have ev : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") =
      P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by
    rw [es]
    ring
  obtain ⟨hX, hw, _⟩ := L.pow_mul_exponent_mul_pow_of_int hm hr hv ev
  obtain ⟨_, _, _, _, hder, hvalue⟩ := (PolynomialLawsNearPoint.complexWithHeads E).hasDerivAt_sum_of_powers_ratio_eq_zero hr hs hX hw hv hk
  simp only [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero]
  exact ⟨by tauto, by tauto, hder, by linear_combination I.ext.fn "u" [x] * hvalue⟩

def normalizedFunctionSumSample (s : String) : ℂ := if s = "a" then -2 else if s = "s" then 2 else 1

theorem rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.offCutComplex.head! normalizedFunctionSumSample 1 := by
  let power : Expr := (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "m"))
  have ha : AnalyticPowerExpression "x" power := by
    dsimp [power]
    analytic_power_expression
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting]
    norm_num [normalizedFunctionSumSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · have h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads)
        (Function.update normalizedFunctionSumSample "x" 1) power := by
      dsimp [power]
      integral_cut_point_values [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting]
      norm_num [normalizedFunctionSumSample]
      exact ⟨1, by norm_num⟩
    filter_upwards [(ha.local_complex normalizedFunctionSumSample 1 h).2] with a ha'
    exact ⟨by trivial, ha'⟩
  · integral_cut_point_values [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting]
    norm_num [normalizedFunctionSumSample]

end OSR.Rubi
