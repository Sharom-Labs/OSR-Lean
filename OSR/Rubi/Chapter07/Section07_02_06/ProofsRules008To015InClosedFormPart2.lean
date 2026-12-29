module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules008To015
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_02_06.ArccoshClosedFormCharts
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.HalfAngleDomains
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: powers of `a + b θ` with `CoshIntegral` and `SinhIntegral`

`θ` is `arccosh (±1 + d x²)`.  The integrals are those of `OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- RUBI 7.2.6 #8 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have hBody := hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hBody
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, _⟩, hv⟩ := hBody
  replace hb : I.lt 0 (env "a" * (env "b")⁻¹) ∨ env "a" * (env "b")⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hD : ∀ᶠ v in 𝓝 t, (env "a" + env "b" * I.fn .arccosh (1 + env "d" * v ^ 2)) * ((env "b")⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ (env "d") v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  exact rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K C shi chi hDS env t hb0 hd hF hD

/-- RUBI 7.2.6 #8 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_Ioi E)⟩

/-- RUBI 7.2.6 #8 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_slitPlane E)⟩

/-- RUBI 7.2.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.body
        rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hBody := hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hBody
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, _⟩ := hBody
  have hv := (C.halfAnglePairLaws_arccosh_neg_one_add hd ha).eventually_variable_ne_zero
  replace hb : I.lt 0 (env "a" * (env "b")⁻¹) ∨ env "a" * (env "b")⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hD : ∀ᶠ v in 𝓝 t, (env "a" + env "b" * I.fn .arccosh (-1 + env "d" * v ^ 2)) * ((env "b")⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ (env "d") v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  exact rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K C shi chi hDS env t hb0 hd hF hD

/-- RUBI 7.2.6 #9 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_Ioi E)⟩

/-- RUBI 7.2.6 #9 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_slitPlane E)⟩

/-- RUBI 7.2.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have hBody := hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hBody
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, _⟩, hv⟩ := hBody
  replace hb : I.lt 0 (env "a" * (env "b")⁻¹) ∨ env "a" * (env "b")⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hD : ∀ᶠ v in 𝓝 t, (env "a" + env "b" * I.fn .arccosh (1 + env "d" * v ^ 2)) * ((env "b")⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ (env "d") v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  exact rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K C shi chi hDS env t hb0 hd hF hD

/-- RUBI 7.2.6 #14 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_Ioi E)⟩

/-- RUBI 7.2.6 #14 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_slitPlane E)⟩

/-- RUBI 7.2.6 #15 with the added condition, in any interpretation with these laws. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.body
        rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hBody := hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hBody
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, _⟩ := hBody
  have hv := (C.halfAnglePairLaws_arccosh_neg_one_add hd ha).eventually_variable_ne_zero
  replace hb : I.lt 0 (env "a" * (env "b")⁻¹) ∨ env "a" * (env "b")⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hD : ∀ᶠ v in 𝓝 t, (env "a" + env "b" * I.fn .arccosh (-1 + env "d" * v ^ 2)) * ((env "b")⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ (env "d") v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  exact rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K C shi chi hDS env t hb0 hd hF hD

/-- RUBI 7.2.6 #15 with the added condition, over ℝ. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (HalfPowerDerivativeLaws.real E)
      (Section08_05.sinhIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_Ioi E)⟩

/-- RUBI 7.2.6 #15 with the added condition, over ℂ. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads
    rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
          rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (half_add_half_arccosh_mem_slitPlane E)⟩

end OSR.Rubi
