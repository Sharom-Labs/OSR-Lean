module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules040To042ByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegralProductPower
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Integral outer powers of products of function powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral outer order no cut or continuity test on the inner functions is needed. -/
def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder : CalculusRule :=
  { rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting with
    id := "integration.rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder.heads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting] at hc hN ⊢
  read_powers at hc hN ⊢
  obtain ⟨hp, dk, k, hk⟩ := hc
  have near := hN.mono fun x hF => by
    have hsource := hF
    obtain ⟨_, ⟨⟨⟨dv, hv⟩, dw, hw⟩, dz, hz⟩, hu⟩ := hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨k, hk⟩ hv hw hz
      (by simpa only [pow_one_zero L, mul_one] using hu)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hsource key
  rw [mul_comm (env "p") (env "q")]
  obtain ⟨hF, ha, du, dv', dw', dz', h0, pv, pw, pz, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

/-- At integral outer order no cut or continuity test on the inner functions is needed. -/
def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder : CalculusRule :=
  { rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting with
    id := "integration.rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder.heads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting] at hc hN ⊢
  read_powers at hc hN ⊢
  obtain ⟨hp, dk, k, hk⟩ := hc
  have near := hN.mono fun x hF => by
    have hsource := hF
    obtain ⟨_, ⟨⟨dv, hv⟩, dw, hw⟩, hu⟩ := hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨k, hk⟩ hv hw (show P.powDefined 1 0 by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero)
      (by simpa only [pow_one_zero L, mul_one] using hu)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hsource key
  obtain ⟨hF, ha, du, dv', dw', dz', h0, pv, pw, pz, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

/-- At integral outer order no cut or continuity test on the inner functions is needed. -/
def rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder : CalculusRule :=
  { rubi09_03Rule042FunctionTimesFunctionPowerRewriting with
    id := "integration.rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))]
    offCutComplex := [] }

noncomputable def rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder.heads rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder, rubi09_03Rule042FunctionTimesFunctionPowerRewriting] at hc hN ⊢
  read_powers at hc hN ⊢
  obtain ⟨hp, dk, k, hk⟩ := hc
  have near := hN.mono fun x hF => by
    have hsource := hF
    obtain ⟨_, ⟨dv, hv⟩, hu⟩ := hF
    have key := L.integral_product_power_factor (a := env "a") hp ⟨k, hk⟩ hv (show P.powDefined 1 0 by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero) (show P.powDefined 1 0 by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero)
      (by simpa only [pow_one_zero L, mul_one] using hu)
    simp only [zero_mul, pow_one_zero L, mul_one] at key
    exact And.intro hsource key
  obtain ⟨hF, ha, du, dv', dw', dz', h0, pv, pw, pz, hratio, hprod⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (P.pow (env "a") (env "p"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

/-- Every inner function is -1; the multiplier and extracted order are 1. -/
def integralOuterSampleHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.none with
    fn := fun n _ => if n = "u" ∨ n = "k" then 1 else -1
    fnDefined := fun _ _ => True }

/-- The source has a value locally, but each old cut test fails at the sample. -/
def IntegralOuterCutInstance (r old : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation integralOuterSampleHeads
  let P := PowerExtension.complexWithHeads integralOuterSampleHeads
  let env : String → ℂ := fun _ => 1
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
    (∀ e ∈ old.offCutComplex, evalWithPowers I P (Function.update env "x" 1) e ∉ Complex.slitPlane)

theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder_instance :
    IntegralOuterCutInstance rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction := by
  simp only [IntegralOuterCutInstance, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingIntegralOuterOrder, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction]
  refine ⟨?_, Eventually.of_forall fun x => ?_, ?_⟩
  all_goals
    norm_num [integralOuterSampleHeads, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff,
      Complex.cpow_one, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder_instance :
    IntegralOuterCutInstance rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction := by
  simp only [IntegralOuterCutInstance, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingIntegralOuterOrder, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction]
  refine ⟨?_, Eventually.of_forall fun x => ?_, ?_⟩
  all_goals
    norm_num [integralOuterSampleHeads, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff,
      Complex.cpow_one, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder_instance :
    IntegralOuterCutInstance rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction := by
  simp only [IntegralOuterCutInstance, rubi09_03Rule042FunctionTimesFunctionPowerRewritingIntegralOuterOrder, rubi09_03Rule042FunctionTimesFunctionPowerRewriting, rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction]
  refine ⟨?_, Eventually.of_forall fun x => ?_, ?_⟩
  all_goals
    norm_num [integralOuterSampleHeads, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff,
      Complex.cpow_one, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
