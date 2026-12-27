module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hyperbolic

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The power shift needs its indicated denominator or inverse exponent, not a selection test. -/
def rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent : CalculusRule := { rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution with
  id := "integration.rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent"
  conditions := [.ne (.var "n") (.int 0),
    .int (Toolkit.productExpression (.int 1) (Toolkit.powerExpression (.var "n") (.int (-1))))] }

private theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.conditions
      rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.body rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.result
      rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.integrals rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.substs := by
  intro env hcs t hF
  simp [rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent, rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn, hn1, hri1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.sech (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.sech_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.sech (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ch1⁻¹ = z3 at *
  field_simp

theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent_holds_real : rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .real :=
  rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent_holds_complex : rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule001PowerOfLinearInSechOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- The power shift needs its indicated denominator or inverse exponent, not a selection test. -/
def rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent : CalculusRule := { rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution with
  id := "integration.rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent"
  conditions := [.ne (.var "n") (.int 0),
    .int (Toolkit.productExpression (.int 1) (Toolkit.powerExpression (.var "n") (.int (-1))))] }

private theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.conditions
      rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.body rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.result
      rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.integrals rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.substs := by
  intro env hcs t hF
  simp [rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent, rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn, hn1, hri1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.csch (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.csch_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.csch (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * sh1⁻¹ = z3 at *
  field_simp

theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent_holds_real : rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .real :=
  rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent_holds_complex : rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_05_11Rule002PowerOfLinearInCschOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
