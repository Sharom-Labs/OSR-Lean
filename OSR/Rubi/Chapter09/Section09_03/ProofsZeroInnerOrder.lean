module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsIntegralOuterFunctionPower
public import OSR.Rubi.Chapter09.Section09_03.StatedRules037To045
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Simplify a nested binomial at zero inner order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Delete the inner binomial power when its order is zero, without restricting the weight. -/
def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder : CalculusRule :=
  { rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting with
    id := "integration.rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.fn "u" (.args [.var "x"]))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")))]
    description := "Remove the zero-order binomial from the base, keeping the arbitrary weight"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.heads : List HeadSemantics := []

private theorem holds_zero_inner_order {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder,
    rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting] at hc hd ⊢
  have hn := hc (.eq (.var "n") (.int 0)) (by simp)
  read_powers at hn hd ⊢
  have h (v : 𝕜) : P.pow v (env "n") = 1 := by
    rw [hn]
    simpa using L.pow.pow_int v 0
  simp only [h, mul_one] at hd ⊢
  exact ⟨⟨hd.1, hd.2.1.1, hd.2.2⟩, trivial⟩

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.heads], fun E _ => ?_⟩
  exact holds_zero_inner_order (InterpretationLaws.realWithHeads E)

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder.heads], fun E _ => ?_⟩
  exact holds_zero_inner_order (InterpretationLaws.complexWithHeads E)

/-- At `x=1`, the zero-order inner base is `-1` and the source is the nonconstant `√(1+x)`. -/
theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder_instance :
    let env : String → ℂ := fun s => if s = "n" then 0 else if s = "v0" then -2 else if s = "p" then 1 / 2 else 1
    let I := FieldInterpretation.complex.withHeadInterpretation integralOuterSampleHeads
    let P := PowerExtension.complexWithHeads integralOuterSampleHeads
    let r := rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body := by
  simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingZeroInnerOrder,
    rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting]
  refine ⟨?_, ?_⟩
  · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · have h := continuousAt_id (x := (1 : ℂ))
    have hq : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (h.const_add 1).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h.eventually_ne one_ne_zero, (h.const_add (-2)).eventually_ne (by norm_num : (-2 : ℂ) + 1 ≠ 0), hq] with x hx hv hq
    norm_num [integralOuterSampleHeads, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_one, Complex.cpow_zero, Function.update]
    have h0 : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by norm_num⟩
    have h1 : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    exact ⟨⟨.inr ⟨hx, h1⟩, .inr ⟨hv, h0⟩⟩, .inl hq⟩

end OSR.Rubi
