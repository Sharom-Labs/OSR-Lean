module

public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules002To009OfBinomialByExpansion
import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.UndefinedWrittenResult
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Partial fractions at a repeated binomial denominator -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private theorem hasDerivAt_proportional_affine_ratio {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {w : 𝕜 → 𝕜} {w' t a b c d : 𝕜} (hw : HasDerivAt w w' t)
    (hB : c + d * w t ≠ 0) (hdet : b * c = a * d) :
    HasDerivAt (fun y => (a + b * w y) / (c + d * w y)) 0 t := by
  refine (((hw.const_mul b).const_add a).div ((hw.const_mul d).const_add c) hB).congr_deriv ?_
  field_simp
  linear_combination w' * hdet

def repeatedBinomial (a b : String) : Expr :=
  .app2 .add (.var a) (.app2 .mul (.var b) (.pow (.var "x") (.var "n")))

def repeatedBinomialDeterminantZero : Condition :=
  .eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

/-- Replace the two proportional binomials by a repeated denominator. The
moving ratio is locally constant, even if both binomial slopes vanish. -/
def rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors : CalculusRule :=
  { rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion with
    id := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.id ++ "RepeatedFactors"
    conditions := [repeatedBinomialDeterminantZero]
    result := .app2 .mul (.app2 .div (repeatedBinomial "a" "b") (repeatedBinomial "c" "d")) (.var "I1")
    integrals := [("I1", .app2 .mul (repeatedBinomial "e" "f") (.pow (repeatedBinomial "a" "b") (.int (-2))))] }

private theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  intro r
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  have h := hF.self_of_nhds
  simp [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors,
    rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, repeatedBinomial, repeatedBinomialDeterminantZero,
    AllConditionsHold, ConditionHolds, TermIsDefined, AllIntegrandsDefined, exprValue, Expr.closed,
    evalWithPowers, DefinedWithPowers, Function.update] at hc h ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨hN, hA, hB⟩ := h
  have hw := L.pow.deriv t n hN
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using hasDerivAt_proportional_affine_ratio hw hB hc
  · generalize P.pow t n = w at *
    field_simp [hA, hB]

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors_holds_real :
    rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors_holds_complex :
    rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors_holds_of_laws InterpretationLaws.complex)

/-- The release states only that the coefficients and exponent are independent of the coordinate. -/
def rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten : CalculusRule :=
  { rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion with
    id := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.id ++ "AsWritten"
    conditions := [] }

private theorem repeatedSampleReal : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
  (show Continuous (fun v : ℝ => 1 + v) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by norm_num))

private theorem repeatedSampleComplex : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
  (show Continuous (fun v : ℂ => 1 + v) by fun_prop).continuousAt.eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))

local macro "readRepeatedComplex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, assignmentWithIntegralValues])

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten_not_holds_real :
    ¬ rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, FieldInterpretation.real]
  · filter_upwards [repeatedSampleReal, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, hv, hx, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten_not_holds_complex :
    ¬ rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten] at hi
    rcases hi with rfl | rfl <;> rfl
  · readRepeatedComplex [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten]
  · filter_upwards [repeatedSampleComplex, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    have hn := Complex.slitPlane_ne_zero hv
    readRepeatedComplex [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, hv, hx, hn, mul_ne_zero hn hn]
  · intro Φ
    readRepeatedComplex [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten]




/-- The original fractions apply for a nonzero determinant, and the
repeated denominator applies for a zero determinant. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten [] [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors] .real := by
  refine ⟨by simp, ?_, ⟨.none, fun _ => 1, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten]
  · filter_upwards [repeatedSampleReal, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    real_defined [CoverageReading.real, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, hv, hx, hv.ne', (mul_pos hv hv).ne']
  · intro E _ env t h
    by_cases hd : env "b" * env "c" = env "a" * env "d"
    · exact ⟨rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors, by simp, by simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors, repeatedBinomialDeterminantZero,
        CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd], h.2⟩
    · refine ⟨rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, by simp, ?_, h.2⟩
      simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact fun h0 => hd (by linear_combination h0)

/-- The case partition also preserves every complex source neighborhood. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten [] [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors] .complex := by
  refine ⟨by simp, ?_, ⟨.none, fun _ => 1, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten]
  · filter_upwards [repeatedSampleComplex, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    have hn := Complex.slitPlane_ne_zero hv
    readRepeatedComplex [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsWritten, hv, hx, hn, mul_ne_zero hn hn]
  · intro E _ env t h
    by_cases hd : env "b" * env "c" = env "a" * env "d"
    · refine ⟨rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors, by simp, ?_, h.2⟩
      readRepeatedComplex [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionRepeatedFactors, repeatedBinomialDeterminantZero, hd]
    · refine ⟨rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, by simp, ?_, h.2⟩
      readRepeatedComplex [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion]
      exact fun h0 => hd (by linear_combination h0)

end OSR.Rubi
