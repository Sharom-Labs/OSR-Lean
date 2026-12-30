module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.AffineMagnitudeReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit (affineMagnitudeScale normalizedAffinePower affine_magnitude_reduction_holds
  AffineMagnitudeLaws InterpretationLaws)

/-- Use only the printed half-order and nonpositive-intercept selectors. -/
def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten : CalculusRule :=
  { rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting with
    id := "integration.rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten"
    conditions := [.eq (.pow (v "p") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))),
      .ge (.int 0) (v "a")] }

def sineCosineSquare : Expr :=
  let phase := add (v "e") (mul (v "f") (v "x"))
  .pow (add (mul (v "c") (.app1 .sin phase)) (mul (v "d") (.app1 .cos phase))) (.int 2)

/-- The sum of magnitudes is positive at every defined source point, even if `a = 0`. -/
def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude : CalculusRule :=
  { rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting with
    id := "integration.rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:34"
    result := mul (.pow affineMagnitudeScale (v "p")) (v "I1")
    integrals := [("I1", normalizedAffinePower sineCosineSquare (v "p"))]
    conditions := [] }

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude_holds_real :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude.HoldsForAllExponents .real :=
  affine_magnitude_reduction_holds InterpretationLaws.real AffineMagnitudeLaws.real
    sineCosineSquare "p" (by decide) (by decide)

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude_holds_complex :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  affine_magnitude_reduction_holds InterpretationLaws.complex AffineMagnitudeLaws.complex
    sineCosineSquare "p" (by decide) (by decide)

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten_covered_by_variants_real :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.CoveredByVariants []
      [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℝ)
    let env : String → ℝ := fun s => if s = "p" then 2⁻¹ else if s = "b" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have K := PowerDerivativeLaws.realWithHeads E
    norm_num [CoverageReading.SourceAt, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, evalWithPowers,
      rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, v, env, K.pow_two, K.pow_neg_one, PowerExtension.realWithHeads, PowerExtension.real]
  · intro E _ env t ⟨_, ht⟩
    exact ⟨rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude, by simp, ⟨by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude], ht⟩⟩

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten_covered_by_variants_complex :
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.CoveredByVariants []
      [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    let env : String → ℂ := fun s => if s = "p" then 2⁻¹ else if s = "b" ∨ s = "d" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [CoverageReading.SourceAt, CoverageReading.complex, ConditionHoldsWithPowers, DefinedWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, evalWithPowers,
      rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, v, env, K.pow_two, K.pow_neg_one, HasValueOffCuts, ConditionHoldsWithPrincipalValues, PowerExtension.complexWithHeads, PowerExtension.complex, PrincipalDomain.complex, Complex.mem_slitPlane_iff, Complex.cpow_neg_one]
    split <;> trivial
  · intro E _ env t ⟨_, ht⟩
    exact ⟨rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude, by simp, ⟨by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingByMagnitude], ht⟩⟩

section
open OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private noncomputable def negativeIntercept (s : String) : ℝ :=
  if s = "a" then -1 else if s = "b" then 2 else if s = "e" then 0 else if s = "p" then 1/2 else 1

/-- The printed half-order test allows `p=1/2` and `a=-1`. At phase zero,
with `b=2`, `c=d=f=1`, the source radicand is `1` but the residual radicand is `-1`. -/
theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten_not_holds_real : ¬ rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.HoldsForAllExponents .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  have state : (CoverageReading.real E).SourceAt rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten negativeIntercept 0 := by
    refine ⟨?_, ?_⟩
    · intro C hC
      simp only [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;>
        real_defined [CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, negativeIntercept, Real.rpow_two, Real.rpow_neg_one]
    · have ct : Continuous (fun v : ℝ => -1 + 2 * (Real.sin v + Real.cos v)^2) := by fun_prop
      have hp : 0 < -1 + 2 * (Real.sin (0 : ℝ) + Real.cos 0)^2 := by norm_num
      filter_upwards [continuousAt_const.eventually_lt ct.continuousAt hp] with v hv
      real_defined [CoverageReading.real, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, negativeIntercept, Real.rpow_two, hv]
  apply not_holdsOnDomain_of_reduction_residual_undefined (r := rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten) rfl negativeIntercept 0
    state.1 state.2 ("I1", rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten.integrals[0]!.2) (by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting]) ?_ h
  have hi : ∀ z : ℤ, (1 : ℝ)/2 ≠ z := by
    intro z hz
    have e : (2*z : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * z = 1 by linarith)
    omega
  real_defined [CoverageReading.real, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAsWritten, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, negativeIntercept, Real.rpow_two, Real.rpow_neg_one, hi]

end

end OSR.Rubi
