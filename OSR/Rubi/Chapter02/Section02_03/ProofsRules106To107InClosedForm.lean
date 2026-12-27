module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReadsDerivative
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

open OSR.Calculus in
/-- `rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.withConstantsOffCut with id := "integration.rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads

theorem rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedFormWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm.heads] <;> decide) rubi02_03Rule106ExpOfFunctionTimesSumOfFunctionAndDerivativeTimesFunctionClosedForm_holds_off_all_cuts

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

open OSR.Calculus in
/-- `rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.withConstantsOffCut with id := "integration.rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads

theorem rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedFormWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads] <;> decide) rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm_holds_off_all_cuts

end OSR.Rubi
