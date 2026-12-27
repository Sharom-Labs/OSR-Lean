module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules008To015
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleDomains
import OSR.Toolkit.HalfAngleIntegralFunctions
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
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * b⁻¹) e1 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .sinh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
      .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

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
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hv := H.eventually_variable_ne_zero
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim
      id (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * b⁻¹) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .cosh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
      .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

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
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e2 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .sinh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2.2 +
    (((b ^ 2)⁻¹ * 2⁻¹) * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
        .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 -
    (I.fn .sinh (θ v * 2⁻¹) * I.fn .cosh (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) *
        C.fn.half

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
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hv := H.eventually_variable_ne_zero
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (hasDerivAt_const_add_const_mul_sq _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e1 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .cosh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.2.1 h6]; field_simp
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2.2 +
    (((b ^ 2)⁻¹ * 2⁻¹) * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
        .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 -
    (I.fn .sinh (θ v * 2⁻¹) * I.fn .cosh (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) *
        C.fn.half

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
