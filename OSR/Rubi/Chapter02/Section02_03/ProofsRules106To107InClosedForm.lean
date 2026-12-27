module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Laws
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `F ^ u` times a function that makes the integrand a derivative -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 2.3 #105 -/
theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) (hD : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.conditions rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.body rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.result := by
  intro env hcs t hF
  clear hcs
  simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, K.pow_neg_one, hD.val, hD.dom,
    -eventually_and, -mul_inv_rev] at hF ⊢
  have h := hF.self_of_nhds
  have h1 := h.1.2.2.1.2.1.self_of_nhds.2.1.2.2
  have hL := h.1.2.2.1.2.1.self_of_nhds.2.2
  have hy := h.1.2.2.2.2.elim id (K.ne_zero _ _)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := h.1.2.2.1.2.1.self_of_nhds
    exact ⟨h.1.1, h3.1, h3.2.1, .inl h3.2.2⟩
  · refine ((B.hasDerivAt_pow_comp C h1.2.hasDerivAt (hF.mono fun v h => h.1.1.2)).mul
      h.1.2.2.1.2.2.hasDerivAt).congr_deriv ?_
    generalize deriv (fun v => I.ext.fn "v" [v] * I.ext.fn "y" [v] *
      (I.ln (env "F") * deriv (fun v => I.ext.fn "u" [v]) v)⁻¹) t = D
    have h4 := hL.1
    have h5 := hL.2
    field_simp

/-- The leading coefficient of a polynomial with a degree is not 0. -/
theorem Section02_03.leading_coefficient_ne_zero {E : HeadInterpretation 𝕜} (hC : E.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : E.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) {f : PartialFunction 𝕜}
    (h : E.bindDefined Heads.polynomialDegree.sym [f] []) :
    E.bind Heads.polynomialCoefficient.sym [f.val] [E.bind Heads.polynomialDegree.sym [f.val] []] ≠ 0 := by
  have h1 := (hX.2 _ _).1 h
  rw [(coefficient_head_eq_polynomial_coeff hC h1.1 _ (exponent_head_eq_natDegree hX f)).2]
  exact Polynomial.leadingCoeff_ne_zero.2 h1.2

/-- RUBI 2.3 #106 -/
theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (hD : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.conditions rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.body rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.result := by
  intro env hcs t hF
  simp only [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm, List.forall_mem_cons, conditionHoldsWithPowers_pred] at hcs
  obtain ⟨⟨-, -, hu⟩, ⟨-, -, hv⟩, ⟨-, -, hw⟩, hn, ⟨-, -, hid⟩, -⟩ := hcs
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm, K.pow_neg_one, hD.val, hD.dom, -eventually_and] at hu hv hw hn hid hF ⊢
  obtain ⟨pu, hu⟩ := (hP _ _).1 hu
  obtain ⟨pv, hv⟩ := (hP _ _).1 hv
  replace hid := (hI _ _).1 hid
  have hz := Section02_03.leading_coefficient_ne_zero hC hX hn.2.1.2
  simp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hz
  have h0 := hF.self_of_nhds
  have h1 := hid t
  have du : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := h1.2.1.1.1.2.2.2
  have dv : DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t := h1.2.1.1.2.2.2
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hid v
    exact ⟨⟨⟨h2.2.1.2, h2.1.2, .inl hz⟩, h.1.1⟩, h.1.2.1, K.defined_add_one h.1.2.2⟩
  · have h3 := ((B.hasDerivAt_pow_comp C du.hasDerivAt (hF.mono fun v h => h.1.1.2)).mul
      (hasDerivAt_pow_of_hasDerivAt K dv.hasDerivAt (K.defined_add_one h0.1.2.2)))
    have h4 := h1.2.2
    simp only at h4
    have hv0 := K.ne_zero _ _ h0.1.2.2
    have h5 := K.pow_add_one (env "n") hv0
    clear hid hn h1 hF hP hC hX hI hu hv hw hD
    generalize deriv (fun v => I.ext.fn "v" [v]) t = v' at *
    generalize deriv (fun v => I.ext.fn "u" [v]) t = u' at *
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "w" [v]]
      [I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "w" [v]] []] = c at *
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ _ [I.ext.bind ⟨"rubi1", "Expon"⟩ _ []] = z at *
    have h6 := (h3.const_mul (c * z⁻¹)).congr_of_eventuallyEq
      (.of_forall fun v => (mul_assoc (c * z⁻¹) (P.pow (env "F") (I.ext.fn "u" [v]))
        (P.pow (I.ext.fn "v" [v]) (env "n" + 1))))
    refine h6.congr_deriv ?_
    rw [h5]
    field_simp
    linear_combination -P.pow (env "F") (I.ext.fn "u" [t]) * P.pow (I.ext.fn "v" [t]) (env "n") * h4

theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_real : rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads]) hE)⟩

theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_off_all_cuts : rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.HoldsOffAllCutsWithHeads rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads]) hE)⟩

private theorem hasDerivAt_cpow_constant_base (E : HeadInterpretation ℂ) {F t u' : ℂ} {u : ℂ → ℂ}
    (hF : F ≠ 0) (hu : HasDerivAt u u' t) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    HasDerivAt (fun v => P.pow F (u v)) (P.pow F (u t) * (I.ln F * u')) t := by
  change HasDerivAt (fun v => F ^ u v) (F ^ u t * (Complex.log F * u')) t
  simpa only [Complex.cpow_def_of_ne_zero hF] using (hu.const_mul (Complex.log F)).cexp

private theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_principal_formula (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads) :
    rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.varyingVariables)
      (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex) rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.body := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads]) hE
  intro env hcs t hF
  clear hcs
  simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args, PrincipalDomain.complex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, K.pow_neg_one, hD.val, hD.dom,
    -eventually_and, -mul_inv_rev] at hF ⊢
  have h := hF.self_of_nhds
  have h1 := h.1.2.2.1.2.1.self_of_nhds.2.1.2.2
  have hL := h.1.2.2.1.2.1.self_of_nhds.2.2
  have hy := h.1.2.2.2.2.elim id (K.ne_zero _ _)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := h.1.2.2.1.2.1.self_of_nhds
    exact ⟨h.1.1, h3.1, h3.2.1, .inl h3.2.2⟩
  · refine ((hasDerivAt_cpow_constant_base E h.1.1.2 h1.2.hasDerivAt).mul
      h.1.2.2.1.2.2.hasDerivAt).congr_deriv ?_
    generalize deriv (fun v => I.ext.fn "v" [v] * I.ext.fn "y" [v] *
      (I.ln (env "F") * deriv (fun v => I.ext.fn "u" [v]) v)⁻¹) t = D
    have h4 := hL.1
    have h5 := hL.2
    field_simp

theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_complex : rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads, Heads.derivative], fun E hE => ⟨fun h => absurd rfl h, ⟨?_, ?_⟩⟩⟩
  · intro _ _ _ _ e he
    cases he
  · exact rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_principal_formula E hE

theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_real : rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads, Heads.derivative, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.identicallyEqual], fun E hE =>
    rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) hE) (hE Heads.isPolynomial (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.identicallyEqual (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)⟩

theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_off_all_cuts : rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.HoldsOffAllCutsWithHeads rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads, Heads.derivative, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.identicallyEqual], fun E hE =>
    rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) hE) (hE Heads.isPolynomial (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
      (hE Heads.identicallyEqual (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)⟩

private theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_principal_formula (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads) :
    rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.varyingVariables)
      (ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex) rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.body := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) hE
  have hP := hE Heads.isPolynomial (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl
  have hC := hE Heads.polynomialCoefficient (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl
  have hI := hE Heads.identicallyEqual (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl
  intro env hcs t hF
  simp only [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPrincipalValues] at hcs
  obtain ⟨⟨-, -, hu⟩, ⟨-, -, hv⟩, ⟨-, -, hw⟩, hn, ⟨-, -, hid⟩, -⟩ := hcs
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args, PrincipalDomain.complex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm, K.pow_neg_one, hD.val, hD.dom, -eventually_and] at hu hv hw hn hid hF ⊢
  obtain ⟨pu, hu⟩ := (hP _ _).1 hu
  obtain ⟨pv, hv⟩ := (hP _ _).1 hv
  replace hid := (hI _ _).1 hid
  simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.args, DefinedSomewhere,
    Defined, DefinedArguments, evalWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctions, evalBodies, eval, evalArguments, hD.dom, hD.val, -eventually_and] at hid
  have hz := Section02_03.leading_coefficient_ne_zero hC hX hn.2.1.2
  simp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hz
  have h0 := hF.self_of_nhds
  have h1 := hid t
  have du0 := h1.2.1.1.1.2.2.2
  have dv0 := h1.2.1.1.2.2.2.2
  simp [evalBodiesAsFunctions, evalBodies, eval, evalArguments, evalArgumentsWithPowers,
    evalWithPowers, Defined, DefinedArguments, hD.dom] at du0 dv0
  have du : DifferentiableAt ℂ (fun v => I.ext.fn "u" [v]) t := du0.2
  have dv : DifferentiableAt ℂ (fun v => I.ext.fn "v" [v]) t := dv0.2
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hid v
    have dl := definedWithPowers_of_hasValueOffCuts (PrincipalValueLaws.complexWithHeads E) (by decide) h2.2.1.2
    have dr := definedWithPowers_of_hasValueOffCuts (PrincipalValueLaws.complexWithHeads E) (by decide) h2.1.2
    simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctions, evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere,
      hD.dom, hD.val, -eventually_and] at dl dr
    exact ⟨⟨⟨dl, dr, hz⟩, h.1.1⟩, h.1.2.1, K.defined_add_one h.1.2.2⟩
  · have h3 := ((hasDerivAt_cpow_constant_base E h0.1.1.2 du.hasDerivAt).mul
      (hasDerivAt_pow_of_hasDerivAt K dv.hasDerivAt (K.defined_add_one (u := I.ext.fn "v" [t]) h0.1.2.2)))
    have h4 := h1.2.2
    simp [evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions,
      evalBodies, eval, evalArguments, hD.val] at h4
    have hv0 := K.ne_zero _ _ h0.1.2.2
    have h5 := K.pow_add_one (env "n") hv0
    clear hid hn h1 hF hP hC hX hI hu hv hw du0 dv0 hD
    generalize deriv (fun v => I.ext.fn "v" [v]) t = v' at *
    generalize deriv (fun v => I.ext.fn "u" [v]) t = u' at *
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "w" [v]]
      [I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "w" [v]] []] = c at *
    generalize hzdef : I.ext.bind ⟨"rubi1", "Coeff"⟩ _ [I.ext.bind ⟨"rubi1", "Expon"⟩ _ []] = z at *
    have hz0 : z ≠ 0 := fun he => hz (hzdef.trans he)
    have h6 := (h3.const_mul (c * z⁻¹)).congr_of_eventuallyEq
      (.of_forall fun v => (mul_assoc (c * z⁻¹) (P.pow (env "F") (I.ext.fn "u" [v]))
        (P.pow (I.ext.fn "v" [v]) (env "n" + 1))))
    refine h6.congr_deriv ?_
    rw [h5]
    dsimp only [I] at *
    generalize (PowerExtension.complexWithHeads E).pow (env "F") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t]) = f at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] = V at *
    generalize (PowerExtension.complexWithHeads E).pow V (env "n") = g at *
    field_simp [hz0, hv0]
    linear_combination -f * g * h4

theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_complex : rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads, Heads.derivative, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.identicallyEqual], fun E hE => ⟨fun h => absurd rfl h, ⟨?_, ?_⟩⟩⟩
  · intro _ _ _ _ e he
    cases he
  · exact rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_principal_formula E hE

private def exponentSampleHeads (E : HeadInterpretation ℂ) : HeadInterpretation ℂ :=
  { E with fn := fun name args => if name = "u" then args.headD 0 else 1
           fnDefined := fun _ _ => True }

private theorem admits_exponentSampleHeads {E : HeadInterpretation ℂ} {hs : List HeadSemantics}
    (hE : E.Admits HeadSemantics.complex hs) : (exponentSampleHeads E).Admits HeadSemantics.complex hs :=
  fun k hk m hm => by cases m <;> exact hE k hk _ hm

/-- The complex test parameters for the exponential rules. -/
def exponentSampleEnv (name : String) : ℂ := if name = "F" then -2 else 0

private theorem log_negative_two_ne_zero : Complex.log (-2 : ℂ) ≠ 0 := by
  intro h
  have he := Complex.exp_log (by norm_num : (-2 : ℂ) ≠ 0)
  rw [h, Complex.exp_zero] at he
  norm_num at he

/-- The complex rule applies with `F = -2`, `u(x) = x`, and `v(x) = y(x) = 1`. -/
theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads ∧
      ∀ t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex ["x"] (Function.update exponentSampleEnv "x" t)
        rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_complex.1
  have hE := admits_exponentSampleHeads hE
  have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads]) hE
  have hdv (f : ℂ → ℂ) (t : ℂ) : E.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t := hD.val f t
  have hdd (f : PartialFunction ℂ) (t : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
      (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt ℂ f.val t := hD.dom f t
  refine ⟨_, hE, fun t => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads (exponentSampleHeads E)
  simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex,
    DefinedSomewhere, Defined, DefinedArguments, evalWithPowers, evalArgumentsWithPowers,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Expr.closed, K.pow_neg_one,
    hD.val, hD.dom, exponentSampleEnv, exponentSampleHeads, FieldInterpretation.withHeadInterpretation, hdv, hdd, FieldInterpretation.complex, log_negative_two_ne_zero]
  exact ⟨⟨-1, by norm_num [intValue?_eq_some_iff]⟩, Or.inl ⟨-1, by norm_num [intValue?_eq_some_iff]⟩⟩

private theorem sample_polynomial_constant (c : ℂ) :
    Heads.IsPolynomialFunction ⟨fun _ => c, fun _ => True⟩ :=
  ⟨Polynomial.C c, by simp⟩

private theorem sample_polynomial_of_function (c : ℂ) :
    Heads.polynomialOfFunction (fun _ => c) = Polynomial.C c :=
  Heads.polynomialOfFunction_eq (by simp)

/-- The complex rule applies with `F = -2`, `n = 0`, `u(x) = x`, and `v(x) = w(x) = 1`. -/
theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads ∧
      (∀ c ∈ rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.conditions,
        ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          .complex exponentSampleEnv c) ∧
      ∀ t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex ["x"] (Function.update exponentSampleEnv "x" t)
        rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_complex.1
  have hE := admits_exponentSampleHeads hE
  have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) hE
  have hP := (hE Heads.isPolynomial (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
  have hC := (hE Heads.polynomialCoefficient (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
  have hX := (hE Heads.polynomialDegree (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
  have hI := (hE Heads.identicallyEqual (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads]) _ rfl)
  have hdv (f : ℂ → ℂ) (t : ℂ) : E.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t := hD.val f t
  have hdd (f : PartialFunction ℂ) (t : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
      (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt ℂ f.val t := hD.dom f t
  simp only [HeadInterpretation.GivesMeaning, Heads.isPolynomial, Heads.polynomialCoefficient,
    Heads.polynomialDegree, Heads.identicallyEqual, exponentSampleHeads] at hP hC hX hI
  refine ⟨_, hE, ?_, fun t => ?_⟩
  · simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm,
      ConditionHoldsWithPrincipalValues, HaveValuesSomewhereOffCuts, evalBodiesOffCuts,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex,
      DefinedSomewhere, Defined, DefinedArguments, evalWithPowers, evalArgumentsWithPowers,
      evalBodies, evalBodiesAsFunctions, eval, evalArguments, Expr.closed,
      hD.dom, hD.val, exponentSampleEnv, exponentSampleHeads, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, hdv, hdd, hP, hC.1, hC.2, hX.1, hX.2, hI, Heads.isPolynomialMeaning,
      Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning, Heads.identicallyEqualMeaning]
    simp only [Heads.isPolynomialMeaning, Heads.identicallyEqualMeaning] at hP hI
    rw [hP, hP, hI]
    have hp : Heads.IsPolynomialFunction (⟨fun v => v, fun _ => True⟩ : PartialFunction ℂ) :=
      ⟨Polynomial.X, by simp⟩
    have hn : Heads.natValue? (0 : ℂ) = some 0 := by
      classical
      unfold Heads.natValue?
      split
      · rename_i h
        have he := h.choose_spec
        exact congrArg some (by exact_mod_cast he)
      · exact False.elim (by rename_i h; exact h ⟨0, by simp⟩)
    simp [hp, sample_polynomial_constant, sample_polynomial_of_function, hn, log_negative_two_ne_zero]
  · simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex,
      evalWithPowers, evalArgumentsWithPowers, Expr.closed, exponentSampleEnv, exponentSampleHeads,
      FieldInterpretation.withHeadInterpretation]
    exact .inl (Or.inl (by norm_num))

end OSR.Rubi
