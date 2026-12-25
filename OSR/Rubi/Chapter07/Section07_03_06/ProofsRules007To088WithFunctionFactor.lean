module

public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules008To031OfExpOfArctanhAndQuadraticBinomialPowerByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules030To047ByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules082To088ByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRule047FunctionTimesExpOfArccothRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingPart2
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsReciprocalPowers
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules007To088WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 7.3.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_real)

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_complex)

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor.heads rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_real)

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor.heads rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor
    .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients_holds_complex)

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real)

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex)

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting_holds_real)

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor.heads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts_holds_complex

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_real)

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_complex)

/-- Multiplying by an arbitrary function does not change the disjoint real domains of the two inverse hyperbolic tangents. -/
theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor_no_common_real_domain :
    rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor.NoCommonRealDomain rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor])]; simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor])]; simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor]
  simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor, List.lookup] at hF hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hI
  have hF := hF.2
  have hI := hI.2
  have h3 : env "a" * v ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  rw [← mul_inv_rev] at hF
  generalize env "a" * v = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor.heads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts_holds_complex

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor.heads
    rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_real

theorem rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor.heads
    rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_complex

/-- Multiplying by an arbitrary function does not change the disjoint real domains of the two inverse hyperbolic tangents. -/
theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor_no_common_real_domain :
    rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.NoCommonRealDomain rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, List.lookup] at hF hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hc, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, -mul_inv_rev] at hF hI
  have hF := hF.2
  have hI := hI.2
  have h3 : env "c" * (env "a" + env "b" * v) ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  generalize env "c" * (env "a" + env "b" * v) = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting_holds_complex

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real)

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex)

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real)

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex)

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_real)

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor.heads
    rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_complex)

end OSR.Rubi
