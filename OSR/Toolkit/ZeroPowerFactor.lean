module

public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ZeroPowerIdentity

@[expose] public section

/-! # Removing only a zero-order factor from a recursive integrand -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem InterpretationLaws.pow_eq_one_of_zero_order {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {p : K} (hp : p = 0) (u : K) : P.pow u p = 1 := by
  subst p
  simpa only [Int.cast_zero, zpow_zero] using L.pow.pow_int u 0

macro "zero_power_factor_reduce" v:ident old:ident L:term:max : tactic => `(tactic| (
  let laws := $L
  refine laws.reductionHolds_of_linear_combination (by decide) fun env h x hF => ?_
  slope_values [$v:ident] at h hF ⊢
  slope_values [$old:ident] at hF ⊢
  simp only [AllIntegrandsDefined, and_true]
  slope_values [$v:ident] at ⊢
  have one := laws.pow_eq_one_of_zero_order h
  refine ⟨?_, ?_⟩
  · first | exact hF.2 | exact ⟨hF.1.2, hF.2⟩ | tauto
  · simp only [assignmentWithIntegrals, Function.update_of_ne, Function.update_self, String.reduceEq,
      ne_eq, not_false_eq_true, ite_true, zpow_neg_one, zpow_ofNat, Int.cast_ofNat, exprValue, evalWithPowers, evalArgumentsWithPowers, Function.update_self, one, one_mul, mul_one]))

end OSR.Toolkit
