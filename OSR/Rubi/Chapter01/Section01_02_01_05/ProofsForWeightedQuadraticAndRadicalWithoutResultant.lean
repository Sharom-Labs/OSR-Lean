module

public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsWithPrincipalValues
public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsForQuadraticAndRadicalWithoutResultant
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-! # Split the actual denominator with an affine numerator

The three affine-weighted historical expansions divide by the square root of the resultant
between two quadratics. The source need not be singular where this constant
vanishes. Split the denominator into linear factors, preserving the square
root of the other quadratic, or normalize the affine denominator when its
quadratic coefficient vanishes. The numerator follows the inverse coordinate.
-/

namespace OSR.Rubi.WeightedQuadraticAndRadicalWithoutResultant
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open QuadraticAndRadicalWithoutResultant (Form v z add sub mul divE powE squareExpr x a b c d e f
  diff disc otherDisc negAC back coordinate atInverse affine_or_quadratic back_at_coordinate evaluated_coordinate evaluated_back)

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
-- The weighted original tests the other mixed coefficient.
abbrev cross := diff (mul b d) (mul a e)

abbrev writtenTests : Form → List Condition
  | .both => [.ne disc (z 0), .ne otherDisc (z 0), .ne cross (z 0), .gt (z 0) disc]
  | .firstBinomial => [.ne otherDisc (z 0), .gt (z 0) negAC]
  | .secondBinomial => [.ne disc (z 0), .gt (z 0) disc]

/-- The original 4.17.3.0 selectors, not the generated resultant guard. -/
def printedFor (r : CalculusRule) (form : Form) : CalculusRule := { r with
  id := r.id ++ "AsPrinted"
  conditions := writtenTests form }

abbrev asPrinted (form : Form) : CalculusRule := printedFor (parent form) form

/-- Reuse the existing split proofs without factoring the other quadratic
or changing its square-root branch. Only the discharge of selectors is new. -/
def splitFor (r : CalculusRule) (form : Form) : CalculusRule := { r with
  id := r.id ++ "SplitDenominator"
  conditions := (splitRule form).conditions
  result := (splitRule form).result
  integrals := (splitRule form).integrals }

abbrev splitDenominator (form : Form) : CalculusRule := splitFor (parent form) form

abbrev affineParent (secondBinomial : Bool) := parent (if secondBinomial then .secondBinomial else .both)
abbrev affineResidual (secondBinomial : Bool) :=
  mul (add g (mul h back)) (powE (mul x (.app2 .root (atInverse secondBinomial) (z 2))) (z (-1)))

/-- The affine denominator becomes the coordinate itself. Compose the same
radical with the inverse affine map, without splitting its branch. -/
def affineFor (r : CalculusRule) (secondBinomial : Bool) : CalculusRule := { r with
  id := r.id ++ "AffineDenominatorCoordinate"
  shape := .antiderivSubst
  conditions := [.eq c (z 0), .ne b (z 0)]
  result := mul (divE (z 1) b) (.var "I1")
  substs := [("I1", coordinate)]
  integrals := [("I1", affineResidual secondBinomial)] }

abbrev affineDenominator (secondBinomial : Bool) : CalculusRule := affineFor (affineParent secondBinomial) secondBinomial

/-- All the split results are already certified for the same integrand,
including principal values of constant square roots on their cuts. -/
theorem split_holds_complex (form : Form) : (splitDenominator form).HoldsForAllExponents .complex := by
  cases form
  · exact rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex
  · exact rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex
  · exact rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex

section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

/-- Local inverse transfer for the affine chart. At every nearby source
point the two radical arguments are literally equal as field values. -/
theorem affine_holds_of_laws (L : InterpretationLaws I P) (secondBinomial : Bool) :
    SubstitutionHoldsForAllExponents I P "x" (affineDenominator secondBinomial).conditions
      (affineParent secondBinomial).body (affineDenominator secondBinomial).result
      (affineDenominator secondBinomial).integrals (affineDenominator secondBinomial).substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hc t hF => ?_
  have hc0 : env "c" = 0 := by
    simpa [c, z, v, evalWithPowers] using (hc (.eq c (z 0)) (by simp [affineDenominator, affineFor])).2.2
  have hb : env "b" ≠ 0 := by
    simpa [b, z, v, evalWithPowers] using (hc (.ne b (z 0)) (by simp [affineDenominator, affineFor])).2.2
  refine ⟨1/env "b", env "b", .of_forall fun u => ?_, ?_, hb, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simpa only [evaluated_coordinate] using hasStrictDerivAt_affine (env "a") (env "b") t
  · filter_upwards [hF] with u hu
    rw [evaluated_coordinate]
    have hu' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hu
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, g, h, z, v,
        rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, Expr.closed,
        evaluated_back env hb u, back_at_coordinate (a := env "a") hb, back, divE, sub, hc0, hb, L.pow.pow_two, zpow_ofNat] at hu' ⊢ <;> tauto
  · rw [evaluated_coordinate]
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, g, h, z, v,
        rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        evalWithPowers, evaluated_back env hb t, back_at_coordinate (a := env "a") hb, hc0, L.pow.pow_two, L.pow.pow_neg_one] <;>
      field_simp [hb]
  · intro Φ u
    simp [affineDenominator, affineFor, mul, divE, b, z, v, evalWithPowers, DefinedWithPowers, hb,
      assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]

/-- The affine chart only needs a nonzero affine slope; the other quadratic
can have any discriminant. -/
theorem affine_holds_complex (secondBinomial : Bool) :
    (affineDenominator secondBinomial).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by cases secondBinomial <;> decide)
  cases secondBinomial <;> exact affine_holds_of_laws InterpretationLaws.complex _

end

private def sample (form : Form) (s : String) : ℂ := match form with
  | .secondBinomial => if s = "a" then 2 else if s = "b" then Complex.I else if s = "e" then 0 else 1
  | _ => if s = "d" then 2 else if s = "e" then Complex.I else if s = "b" then 0 else 1

local macro "radical_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, sample, asPrinted, printedFor, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup] $[$loc]?)

private theorem sample_conditions (form : Form) :
    ∀ s ∈ (asPrinted form).conditions, (CoverageReading.complex HeadInterpretation.none).condition (sample form) s := by
  cases form <;> radical_witness [sample]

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
  cases form <;> radical_witness [hU, hV, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV,
    complex_sqrt_ne_zero hU, complex_sqrt_ne_zero hV]

/-- With the two polynomials `1+x²` and `2+i*x+x²`, interchanged for the
second-binomial row, the resultant is zero but the source is regular at zero. -/
theorem written_not_holds (form : Form) : ¬ (asPrinted form).HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted form)
    (by cases form <;> rfl) ?_ (sample form) 0 (sample_conditions form) ?_ ?_
  · intro i hi
    cases form <;> radical_witness [sample] at hi <;> rcases hi with rfl | rfl <;> rfl
  · simpa only [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      FieldInterpretation.complex, PowerExtension.complex] using sample_body form
  · intro Φ h
    cases form <;> have hb := h.1.1.2 <;>
      radical_witness [ComplexFunctions.sqrt, Complex.zero_cpow] at hb

/-- The same witness makes the written source range inhabited for coverage. -/
theorem inhabited_written (form : Form) :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex [] ∧ (CoverageReading.complex E).SourceAt (asPrinted form) env t :=
  ⟨HeadInterpretation.none, sample form, 0, by simp [HeadInterpretation.Admits],
    sample_conditions form, sample_body form⟩

end OSR.Rubi.WeightedQuadraticAndRadicalWithoutResultant
