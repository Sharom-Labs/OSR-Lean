module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsForTwoAffineQuadraticOrderResonance
public import OSR.Toolkit.AffineWeightByQuadraticDegree
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section

/-! # Two affine weights in the coordinate of a degree-one power

The product of the weights is a polynomial of degree two in the affine
radicand. Each of its terms gives an unweighted residual whose order
is a nonnegative integer shift of the original order. This chart uses
neither a denominator in the exponent nor any new source cuts.

In particular, the formula does not split at the exponents where an
explicit primitive of an individual residual would require a logarithm.
The residuals retain the source coordinate and are checked at the same
points as the original expression.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

open AffineWeightByQuadraticDegree

/-- Change the result only: the polynomial in the affine radicand shifts the residual orders. -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm.id ++ "AtDegreeOne"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13"
    shape := .antiderivRec
    conditions := linearTests
    result := linearResult
    integrals := linearIntegrals }

/-- There is no extra order condition on the degree-one chart. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne_holds_real :
    rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne.HoldsForAllExponents .real :=
  degree_one InterpretationLaws.real

/-- Integer shifts of the same affine base preserve the complex branch. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne_holds_complex :
    rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (degree_one InterpretationLaws.complex)

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

private noncomputable def witness {K : Type} [Field K] (s : String) : K :=
  if s = "p" then -3/2 else if s = "b" ∨ s = "g" then 0 else 1

private theorem real_witness : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+t^2 :=
  Filter.Eventually.of_forall fun t => by positivity

private theorem complex_witness : ∀ᶠ t : ℂ in 𝓝 1, 1+t^2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1+t^2) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff, CoverageReading.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one])


/-- The written balance at the resonant order forces the leading weight to vanish. -/
private theorem weight_leading_zero {K : Type} [Field K] [CharZero K]
    {a b c d e f g p : K} (hΔ : b^2 + -(4*a*c) ≠ 0) (hp : 2*p+3=0)
    (hbal : b^2*e*g*(p+2) + -(2*a*c*e*g) + c*(2*c*d*f + -(b*(e*f+d*g)))*(2*p+3)=0) :
    e*g = 0 := by
  have heq : (b^2 + -(4*a*c))*(e*g) = 0 := by
    linear_combination 2*hbal - (b^2*e*g + 2*c*(2*c*d*f + -(b*(e*f+d*g))))*hp
  exact (mul_eq_zero.mp heq).resolve_left hΔ

/-- The corrected cases and the literal formula cover the written source domain. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted []
      [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate] .real := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [real_witness] with t h
    real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness, h, h.ne']
  · intro E _ env t ht
    have hΔ : env "b"^2 + -(4*env "a"*env "c") ≠ 0 := by
      have h := ht.1 (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      simpa [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, evalWithPowers, PowerExtension.real,
        PowerExtension.realWithHeads, Real.rpow_natCast, Int.cast_ofNat] using h.2.2
    by_cases hc : env "c" = 0
    · have hb : env "b" ≠ 0 := fun hb => hΔ (by simp [hb, hc])
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, hc, hb]
    by_cases hp : 2*env "p"+3 = 0
    · have hbal : env "b"^2*env "e"*env "g"*(env "p"+2) + -(2*env "a"*env "c"*env "e"*env "g") +
          env "c"*(2*env "c"*env "d"*env "f" + -(env "b"*(env "e"*env "f"+env "d"*env "g")))*(2*env "p"+3) = 0 := by
        have h := ht.1 (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
        simpa [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, evalWithPowers, PowerExtension.real,
          PowerExtension.realWithHeads, Real.rpow_natCast, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h.2.2
      have hw := weight_leading_zero hΔ hp hbal
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, hΔ, hp, hw]
    · have hp₁ : env "p"+1 ≠ 0 := by
        have h := ht.1 (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
        intro hp₁
        have hz : env "p" = -1 := by linear_combination hp₁
        simp [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, evalWithPowers, hz] at h
      have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hc)) hp₁) hp
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, by simp, ?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl)
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hd]

/-- The corrected cases and the literal formula cover the written source domain. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted []
      [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness]
  · filter_upwards [complex_witness] with t h
    read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedForm, witness, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    have hΔ : env "b"^2 + -(4*env "a"*env "c") ≠ 0 := by
      have h := ht.1 (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, evalWithPowers, PowerExtension.complex,
        PowerExtension.complexWithHeads, Complex.cpow_natCast, Int.cast_ofNat] using h.2.2
    by_cases hc : env "c" = 0
    · have hb : env "b" ≠ 0 := fun hb => hΔ (by simp [hb, hc])
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtDegreeOne, hc, hb]
    by_cases hp : 2*env "p"+3 = 0
    · have hbal : env "b"^2*env "e"*env "g"*(env "p"+2) + -(2*env "a"*env "c"*env "e"*env "g") +
          env "c"*(2*env "c"*env "d"*env "f" + -(env "b"*(env "e"*env "f"+env "d"*env "g")))*(2*env "p"+3) = 0 := by
        have h := ht.1 (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
        simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, evalWithPowers, PowerExtension.complex,
          PowerExtension.complexWithHeads, Complex.cpow_natCast, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h.2.2
      have hw := weight_leading_zero hΔ hp hbal
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAtOrderResonance, hΔ, hp, hw]
    · have hp₁ : env "p"+1 ≠ 0 := by
        have h := ht.1 (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
        intro hp₁
        have hz : env "p" = -1 := by linear_combination hp₁
        simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, hz] using h.2.2
      have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (pow_ne_zero 2 hc)) hp₁) hp
      refine ⟨rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, by simp, ?_, ht.2⟩
      intro cond h
      simp only [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl)
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · exact ht.1 _ (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormAsPrinted])
      · read_complex [hd]

end OSR.Rubi
