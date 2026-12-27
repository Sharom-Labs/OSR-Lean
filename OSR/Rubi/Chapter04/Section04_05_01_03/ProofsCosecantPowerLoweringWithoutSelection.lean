module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.ProofsRules001To007OfPowerOfLinearInCscAndCosPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The recurrence needs a nonzero slope for the written inverse, not a sign or order test. -/
def rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection : CalculusRule := { rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction with
  id := "integration.rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:5"
  conditions := [.ne (.var "f") (.int 0)] }

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tandf : ∀ z, I.cos z ≠ 0 → I.tanDefined z) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.conditions
      rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.body
      rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.result rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection, rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hf : f ≠ 0 := hcs
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb4 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := hb3.mono fun x h =>
    tandf _ (ne_zero_pow two_ne_zero (K.ne_zero_of_ne_zero_or_powDefined_neg_one h))
  have hb5 := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have hc0 := tri.2.2.2.2 _ hb4.self_of_nhds
  have hs0 := cscne _ hb1.self_of_nhds
  refine ((((tand e f t hb4.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn .csc (e + f * v)) hb2.self_of_nhds
      (((cscd e f t hb1.self_of_nhds).1.const_mul _).const_add _))).mul_const _).add
        (h1.const_mul _)).congr_deriv ?_
  have h5 : (I.cos (e + f * t) ^ 2)⁻¹ = 1 + I.tan (e + f * t) ^ 2 := by
    rw [tri.1]
    field_simp
    linear_combination -trig.2.2 (e + f * t)
  have h6 : I.fn .cot (e + f * t) = (I.tan (e + f * t))⁻¹ := by
    rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
  have h7 : I.tan (e + f * t) ≠ 0 := by
    rw [tri.1]
    exact mul_ne_zero hs0 (inv_ne_zero hc0)
  rw [h5, h6, K.pow_add_neg_one _ h20]
  generalize P.pow (a + b * I.fn .csc (e + f * t)) m = W
  field_simp
  ring

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_holds_real : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.HoldsForAllExponents .real :=
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear
    Toolkit.hasDerivAt_real_csc_linear_and_cot_linear Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Section04_05_01_03.real_tanDefined_of_cos_ne_zero

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_holds_complex : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Section04_05_01_03.complex_tanDefined_of_cos_ne_zero


/-- At x = 0 the angle is π/4 and the base of the zero-order power is positive. -/
def cosecantPowerLoweringSample : String → ℝ
  | "m" => 0
  | "e" => Real.pi / 4
  | "b" => 1 / 2
  | _ => 1

theorem rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection_instance :
    (∀ c ∈ rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real cosecantPowerLoweringSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update cosecantPowerLoweringSample "x" 0) rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real cosecantPowerLoweringSample c) := by
  refine ⟨by norm_num [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, cosecantPowerLoweringSample], ?_, ?_⟩
  · have hs : 0 < Real.sqrt 2 / 2 := by positivity
    norm_num [rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionWithoutSelection, rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReduction, DefinedWithPowers, evalWithPowers, Function.update,
      cosecantPowerLoweringSample, Expr.closed, PowerExtension.real, FieldInterpretation.real,
      RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, ne_of_gt hs]
    exact Or.inl (by positivity)
  · intro h
    have h0 := h _ (List.mem_of_getElem? (i := 2) (rfl : rubi04_05_01_03Rule005PowerOfLinearInCscOverCosSquaredReductionNondegenerate.conditions[2]? = some _))
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, cosecantPowerLoweringSample,
      PowerExtension.real, FieldInterpretation.real, Expr.closed, Real.rpow_natCast] at h0

end OSR.Rubi
