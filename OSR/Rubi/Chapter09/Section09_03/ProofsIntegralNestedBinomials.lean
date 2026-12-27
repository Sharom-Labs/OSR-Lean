module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsIntegralOuterFunctionPower
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules044To065ByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProductPower
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Integral outer orders of binomials nested in binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem integral_nested_binomial {E : HeadInterpretation ℂ} {a b v n p K : ℂ}
    (hp : ∃ j : ℤ, p = j) (hk : ∃ j : ℤ, K = j)
    (hv : (PowerExtension.complexWithHeads E).powDefined v n)
    (hu : (PowerExtension.complexWithHeads E).powDefined (a + b * (PowerExtension.complexWithHeads E).pow v n) p) :
    let P := PowerExtension.complexWithHeads E
    let U := a + b * P.pow v n
    let W := b + a * P.pow v (-1 * n)
    let e := p + -1 * K
    P.powDefined U e ∧ P.powDefined v (n * e) ∧ P.powDefined W e ∧
      P.pow v (n * e) * P.pow W e ≠ 0 ∧ P.powDefined v (n * p) ∧ P.powDefined W p ∧
      P.pow U e * (P.pow v (n * e) * P.pow W e)⁻¹ = 1 ∧
      P.pow v (n * p) * P.pow W p = P.pow U p := by
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let W := b + a * P.pow v (-1 * n)
  have fac : a + b * P.pow v n = P.pow v n * W := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := a) (c := b) hv).2
  have hw0 : W ≠ 0 := right_ne_zero_of_mul (fac ▸ L.pow.ne_zero _ _ hu)
  have hw := L.pow.int_defined W 1 hw0
  simp only [Int.cast_one] at hw
  have hz : P.powDefined 1 0 := by simpa only [Int.cast_zero] using L.pow.int_defined 1 0 one_ne_zero
  have key := L.integral_product_power_factor (a := 1) hp hk hv hw hz
    (by
      simp only [pow_one_zero L, mul_one, one_mul, L.pow.pow_one]
      exact fac ▸ hu)
  simp only [pow_one_zero L, mul_one, one_mul, L.pow.pow_one, zero_mul] at key
  have h1 : P.pow 1 p = 1 := by obtain ⟨j, rfl⟩ := hp; rw [L.pow.pow_int, one_zpow]
  have hK : P.pow 1 K = 1 := by obtain ⟨j, rfl⟩ := hk; rw [L.pow.pow_int, one_zpow]
  rw [← fac] at key
  rw [h1, hK, one_mul, one_mul] at key
  tauto

/-- Integral `p` and `k(p)` make the factor identically one without either new cut. -/
def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder : CalculusRule :=
  { rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting with
    id := "integration.rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder.heads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting] at hc hN ⊢
  read_powers at hc hN ⊢
  obtain ⟨hp, dk, k, hk⟩ := hc
  have near := hN.mono fun x hF => by
    have hv := hF.2.1.2
    have key := integral_nested_binomial hp ⟨k, hk⟩ hv hF.2.2
    exact And.intro hF (And.intro (L.pow_neg_defined hv) key)
  obtain ⟨hF, hn, du, dv, dw, h0, pv, pw, hratio, hprod⟩ := near.self_of_nhds
  have hn' := show _ from hn
  rw [show -(env "n") = -1 * env "n" by ring] at hn'
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

/-- Integral `p` and `k(p)` make the factor identically one without either new cut. -/
def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder : CalculusRule :=
  { rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting with
    id := "integration.rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting] at hc hN ⊢
  read_powers at hc hN ⊢
  obtain ⟨hp, dk, k, hk⟩ := hc
  have near := hN.mono fun x hF => by
    have hv := hF.2.1.2.2
    have key := integral_nested_binomial hp ⟨k, hk⟩ hv hF.2.2
    exact And.intro hF (And.intro (L.pow_neg_defined hv) key)
  obtain ⟨hF, hn, du, dv, dw, h0, pv, pw, hratio, hprod⟩ := near.self_of_nhds
  have hn' := show _ from hn
  rw [show -(env "n") = -1 * env "n" by ring] at hn'
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h, _⟩ => h)
  · rw [hratio, ← hprod]
    ring

noncomputable def integralNestedBinomialSample (s : String) : ℂ :=
  if s = "v0" then -2 else if s = "a" then 2 else 1

/-- At `x=1` both new bases are `-1`, and the input is defined in a neighborhood. -/
def IntegralNestedBinomialCutPoint (r old : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation integralOuterSampleHeads
  let P := PowerExtension.complexWithHeads integralOuterSampleHeads
  let env := integralNestedBinomialSample
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
    (∀ e ∈ old.offCutComplex, evalWithPowers I P (Function.update env "x" 1) e ∉ Complex.slitPlane)

private theorem integral_nested_binomial_sample_near : ∀ᶠ x : ℂ in 𝓝 1,
    x ≠ 0 ∧ -2 + x ≠ 0 ∧ 2 + (-2 + x) ≠ 0 ∧ 2 + x * (-2 + x) ≠ 0 := by
  have h := continuousAt_id (x := (1 : ℂ))
  refine (h.eventually_ne one_ne_zero).and ((h.const_add (-2)).eventually_ne (by norm_num) |>.and ?_)
  exact ((h.const_add (-2)).const_add 2 |>.eventually_ne (by norm_num)).and
    ((h.mul (h.const_add (-2))).const_add 2 |>.eventually_ne (by norm_num))

theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder_instance :
    IntegralNestedBinomialCutPoint rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction := by
  simp only [IntegralNestedBinomialCutPoint, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingIntegralOuterOrder, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [integralNestedBinomialSample, integralOuterSampleHeads, ConditionHoldsWithPowers,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [integral_nested_binomial_sample_near] with x hx
    norm_num [integralNestedBinomialSample, integralOuterSampleHeads, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_one, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    exact ⟨⟨.inr ⟨hx.1, hi⟩, .inr ⟨hx.2.1, hi⟩⟩, .inr ⟨hx.1, hi⟩⟩
  · norm_num [integralNestedBinomialSample, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_one,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, Function.update, List.forall_mem_cons]

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder_instance :
    IntegralNestedBinomialCutPoint rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction := by
  simp only [IntegralNestedBinomialCutPoint, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingIntegralOuterOrder, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [integralNestedBinomialSample, integralOuterSampleHeads, ConditionHoldsWithPowers,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [integral_nested_binomial_sample_near] with x hx
    norm_num [integralNestedBinomialSample, integralOuterSampleHeads, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_one, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    exact ⟨⟨.inr ⟨hx.1, hi⟩, .inr ⟨hx.2.1, hi⟩⟩, .inr ⟨hx.2.2.2, hi⟩⟩
  · norm_num [integralNestedBinomialSample, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_one,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, Function.update, List.forall_mem_cons]

end OSR.Rubi
