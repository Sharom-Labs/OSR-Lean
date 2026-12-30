module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules008To015
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_02_06.ArccoshClosedFormCharts
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Toolkit.EvenSlopeIntegralAbs
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section

/-! The absolute value keeps the real CoshIntegral in its own domain while
preserving its derivative wherever the source divisor is nonzero. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the real CoshIntegral on its positive argument on both source half-lines. -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument : CalculusRule :=
  { rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCoshIntegralArgument"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
    conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The rewrite preserves the registered integral heads. -/
noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads : List HeadSemantics :=
  rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The transformed result has the required real derivative for either sign. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument_holds_real :
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinhIntegral,
    Heads.coshIntegral], fun E hE => ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CoshIntegral"⟩
  have shi := (Section08_05.sinhIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CoshIntegral"⟩) (by decide)
  have chi := (Section08_05.coshIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cosh_neg
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 ?_⟩
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hc' : env "b" ≠ 0 ∧ env "d" ≠ 0 := by
    simpa [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  have hD : ∀ᶠ v in 𝓝 t, ((env "a" + env "b" * Real.arcosh ((1 : ℝ) + env "d" * v ^ 2)) *
      ((env "b")⁻¹ * 2⁻¹)) ≠ 0 := by
    have hf := hF
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers,
      evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hf
    filter_upwards [hf] with v hv
    exact mul_ne_zero (hv.1.2.elim id (K.ne_zero _ _))
      (mul_ne_zero (inv_ne_zero hc'.1) (by norm_num))
  have chart := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (I := FieldInterpretation.real.withHeadInterpretation A)
      (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) shi chi
      (fun _ => trivial) env t hc'.1 hc'.2 (by simpa [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
      (show _ from hD)
  simpa [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using chart

/-- Use the real CoshIntegral on its positive argument on both source half-lines. -/
def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument : CalculusRule :=
  { rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCoshIntegralArgument"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
    conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The rewrite preserves the registered integral heads. -/
noncomputable def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads : List HeadSemantics :=
  rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The transformed result has the required real derivative for either sign. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument_holds_real :
    rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.HoldsForAllExponentsWithHeads rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinhIntegral,
    Heads.coshIntegral], fun E hE => ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CoshIntegral"⟩
  have shi := (Section08_05.sinhIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CoshIntegral"⟩) (by decide)
  have chi := (Section08_05.coshIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cosh_neg
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hc' : env "b" ≠ 0 ∧ env "d" ≠ 0 := by
    simpa [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  have hD : ∀ᶠ v in 𝓝 t, ((env "a" + env "b" * Real.arcosh ((-1 : ℝ) + env "d" * v ^ 2)) *
      ((env "b")⁻¹ * 2⁻¹)) ≠ 0 := by
    have hf := hF
    simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers,
      evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hf
    filter_upwards [hf] with v hv
    exact mul_ne_zero (hv.2.elim id (K.ne_zero _ _))
      (mul_ne_zero (inv_ne_zero hc'.1) (by norm_num))
  have chart := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (I := FieldInterpretation.real.withHeadInterpretation A)
      (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) shi chi
      (fun _ => trivial) env t hc'.1 hc'.2 (by simpa [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
      (show _ from hD)
  simpa [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using chart

/-- Use the real CoshIntegral on its positive argument on both source half-lines. -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument : CalculusRule :=
  { rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCoshIntegralArgument"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
    conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The rewrite preserves the registered integral heads. -/
noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads : List HeadSemantics :=
  rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The transformed result has the required real derivative for either sign. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument_holds_real :
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinhIntegral,
    Heads.coshIntegral], fun E hE => ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CoshIntegral"⟩
  have shi := (Section08_05.sinhIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CoshIntegral"⟩) (by decide)
  have chi := (Section08_05.coshIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cosh_neg
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 ?_⟩
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hc' : env "b" ≠ 0 ∧ env "d" ≠ 0 := by
    simpa [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  have hD : ∀ᶠ v in 𝓝 t, ((env "a" + env "b" * Real.arcosh ((1 : ℝ) + env "d" * v ^ 2)) *
      ((env "b")⁻¹ * 2⁻¹)) ≠ 0 := by
    have hf := hF
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers,
      evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hf
    filter_upwards [hf] with v hv
    exact mul_ne_zero (hv.1.2.elim id (fun hp hz => K.ne_zero _ _ hp (by simp [show env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arccosh (1 + env "d" * v ^ 2) = 0 from hz])))
      (mul_ne_zero (inv_ne_zero hc'.1) (by norm_num))
  have chart := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (I := FieldInterpretation.real.withHeadInterpretation A)
      (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) shi chi
      (fun _ => trivial) env t hc'.1 hc'.2 (by simpa [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
      (show _ from hD)
  simpa [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using chart

/-- Use the real CoshIntegral on its positive argument on both source half-lines. -/
def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument : CalculusRule :=
  { rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCoshIntegralArgument"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15"
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
    conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The rewrite preserves the registered integral heads. -/
noncomputable def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads : List HeadSemantics :=
  rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The transformed result has the required real derivative for either sign. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument_holds_real :
    rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.HoldsForAllExponentsWithHeads rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinhIntegral,
    Heads.coshIntegral], fun E hE => ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CoshIntegral"⟩
  have shi := (Section08_05.sinhIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CoshIntegral"⟩) (by decide)
  have chi := (Section08_05.coshIntegral_derivativeLaws_real
    (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cosh_neg
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hc' : env "b" ≠ 0 ∧ env "d" ≠ 0 := by
    simpa [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  have hD : ∀ᶠ v in 𝓝 t, ((env "a" + env "b" * Real.arcosh ((-1 : ℝ) + env "d" * v ^ 2)) *
      ((env "b")⁻¹ * 2⁻¹)) ≠ 0 := by
    have hf := hF
    simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers,
      evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hf
    filter_upwards [hf] with v hv
    exact mul_ne_zero (hv.2.elim id (fun hp hz => K.ne_zero _ _ hp (by simp [show env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arccosh (-1 + env "d" * v ^ 2) = 0 from hz])))
      (mul_ne_zero (inv_ne_zero hc'.1) (by norm_num))
  have chart := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart (I := FieldInterpretation.real.withHeadInterpretation A)
      (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) shi chi
      (fun _ => trivial) env t hc'.1 hc'.2 (by simpa [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
        ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
      (show _ from hD)
  simpa [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormWithAbsoluteCoshIntegralArgument, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using chart

end OSR.Rubi
