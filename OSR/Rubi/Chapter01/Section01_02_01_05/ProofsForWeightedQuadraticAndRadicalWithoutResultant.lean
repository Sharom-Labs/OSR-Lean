module

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
public import OSR.Toolkit.QuadraticRadicalCharts
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Split the actual denominator with an affine numerator

The three historical expansions divide by the square root of the resultant
between two quadratics. The source need not be singular where this constant
vanishes. Split the denominator into linear factors, preserving the square
root of the other quadratic, or normalize the affine denominator when its
quadratic coefficient vanishes.
-/

namespace OSR.Rubi.WeightedQuadraticAndRadicalWithoutResultant
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.QuadraticRadicalCharts Filter Topology

abbrev parent : Form → CalculusRule
  | .both => rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion
  | .firstBinomial => rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion
  | .secondBinomial => rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion

abbrev splitRule : Form → CalculusRule
  | .both => rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion
  | .firstBinomial => rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion
  | .secondBinomial => rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion

abbrev g := v "g"
abbrev h := v "h"
abbrev cross := diff (mul b d) (mul a e)

abbrev writtenTests : Form → List Condition
  | .both => [.ne disc (z 0), .ne otherDisc (z 0), .ne cross (z 0), .gt (z 0) disc]
  | .firstBinomial => [.ne otherDisc (z 0), .gt (z 0) negAC]
  | .secondBinomial => [.ne disc (z 0), .gt (z 0) disc]

/-- The original 4.17.3.0 selectors, not the generated resultant guard. -/
def asPrinted (form : Form) : CalculusRule := { parent form with
  id := (parent form).id ++ "AsPrinted"
  conditions := writtenTests form }

/-- Reuse the existing split proofs without factoring the other quadratic
or changing its square-root branch. Only the discharge of selectors is new. -/
def splitDenominator (form : Form) : CalculusRule := { parent form with
  id := (parent form).id ++ "SplitDenominator"
  conditions := (splitRule form).conditions
  result := (splitRule form).result
  integrals := (splitRule form).integrals }

abbrev affineParent (secondBinomial : Bool) := parent (if secondBinomial then .secondBinomial else .both)
abbrev affineResidual (secondBinomial : Bool) :=
  mul (add g (mul h back)) (powE (mul x (.app2 .root (atInverse secondBinomial) (z 2))) (z (-1)))

/-- The affine denominator becomes the coordinate itself. Compose the same
radical with the inverse affine map, without splitting its branch. -/
def affineDenominator (secondBinomial : Bool) : CalculusRule := { affineParent secondBinomial with
  id := (affineParent secondBinomial).id ++ "AffineDenominatorCoordinate"
  shape := .antiderivSubst
  conditions := [.eq c (z 0), .ne b (z 0)]
  result := mul (divE (z 1) b) (.var "I1")
  substs := [("I1", coordinate)]
  integrals := [("I1", affineResidual secondBinomial)] }

/-- All the split results are already certified for the same integrand,
including principal values of constant square roots on their cuts. -/
theorem split_holds_complex (form : Form) : (splitDenominator form).HoldsForAllExponents .complex := by
  cases form
  · exact rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex
  · exact rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex
  · exact rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex

/-- The affine chart preserves the radicand's principal domain at the mapped source point. -/
theorem affine_holds_complex (secondBinomial : Bool) :
    (affineDenominator secondBinomial).HoldsForAllExponents .complex := by
  change (affineDenominator secondBinomial).HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ _
  refine substitution_on_domain_of_local (r := affineDenominator secondBinomial)
    (x := "x") rfl (by cases secondBinomial <;> rfl) rfl rfl rfl rfl fun env hc t hF => ?_
  have hc0 : env "c" = 0 := by
    simpa [c, v, z, evalWithPowers, FieldInterpretation.complex] using (hc (.eq c (z 0)) (by simp [affineDenominator])).2.2
  have hb : env "b" ≠ 0 := by
    simpa [b, v, z, evalWithPowers, FieldInterpretation.complex] using (hc (.ne b (z 0)) (by simp [affineDenominator])).2.2
  refine ⟨1/env "b", env "b", .of_forall fun u => ?_, ?_, hb, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simpa only [evaluated_coordinate] using hasStrictDerivAt_affine (env "a") (env "b") t
  · filter_upwards [hF] with u hu
    rw [evaluated_coordinate]
    have hNeg (n : ℤ) : (-1 : ℂ) = (n : ℂ) ↔ n = -1 := by
      norm_cast
      exact eq_comm
    have hbck := back_at_coordinate (a := env "a") (t := u) hb
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, g, h, z, v,
        rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, affineDenominator,
        FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, eval_int_two_pow,
        hbck, back, divE, sub, hc0, hb, Complex.cpow_natCast, Complex.cpow_neg_one] at hu ⊢ <;> simpa [hNeg] using hu
  · rw [evaluated_coordinate]
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, g, h, z, v,
        rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        affineDenominator, evalWithPowers, FieldInterpretation.complex, evaluated_back env hb t, back_at_coordinate (a := env "a") (t := t) hb, back, divE, sub, hc0, Complex.cpow_natCast, Complex.cpow_neg_one, PowerExtension.complex] <;>
      field_simp [hb]
  · intro Φ u
    simp [affineDenominator, mul, divE, b, z, v, evalWithPowers, HasValueOffCuts, FieldInterpretation.complex, hb,
      assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
      Function.update_of_ne, coordinate, add, mul, a, x]


private def sample (form : Form) (s : String) : ℂ := match form with
  | .secondBinomial => if s = "a" then 2 else if s = "b" then Complex.I else if s = "e" then 0 else 1
  | _ => if s = "d" then 2 else if s = "e" then Complex.I else if s = "b" then 0 else 1


private theorem sample_conditions (form : Form) :
    ∀ s ∈ (asPrinted form).conditions, (CoverageReading.complex HeadInterpretation.none).condition (sample form) s := by
  cases form <;> norm_num [sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, g, h, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup]

private theorem sample_body (form : Form) :
    ∀ᶠ t : ℂ in 𝓝 0, (CoverageReading.complex HeadInterpretation.none).defined
      (asPrinted form) (Function.update (sample form) (asPrinted form).x t) (asPrinted form).body := by
  have hU : ∀ᶠ t : ℂ in 𝓝 0, 1+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => 1+t^2) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have hV : ∀ᶠ t : ℂ in 𝓝 0, 2+Complex.I*t+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => 2+Complex.I*t+t^2) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  filter_upwards [hU, hV] with t hU hV
  have hrU := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hU)
  have hrV := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hV)
  cases form <;> norm_num [hU, hV, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV, hrU, hrV, sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, g, h, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup]

/-- With the two polynomials `1+x²` and `2+i*x+x²`, interchanged for the
second-binomial row, the resultant is zero but the source is regular at zero. -/
theorem written_not_holds (form : Form) : ¬ (asPrinted form).HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted form)
    (by cases form <;> rfl) ?_ (sample form) 0 (sample_conditions form) ?_ ?_
  · intro i hi
    cases form <;> norm_num [sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, g, h, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup] at hi <;> rcases hi with rfl | rfl <;> rfl
  · cases form
    · exact sample_body .both
    · exact sample_body .firstBinomial
    · exact sample_body .secondBinomial
  · intro Φ hh
    cases form <;> have hb := hh.1.1.2 <;>
      norm_num [ComplexFunctions.sqrt, Complex.zero_cpow, sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, g, h, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup] at hb

/-- The same witness makes the written source range inhabited for coverage. -/
theorem inhabited_written (form : Form) :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex [] ∧ (CoverageReading.complex E).SourceAt (asPrinted form) env t :=
  ⟨HeadInterpretation.none, sample form, 0, by simp [HeadInterpretation.Admits],
    sample_conditions form, sample_body form⟩

end OSR.Rubi.WeightedQuadraticAndRadicalWithoutResultant
