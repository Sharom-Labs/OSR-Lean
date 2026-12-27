module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hyperbolic

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The power shift needs its indicated denominator or inverse exponent, not a selection test. -/
def rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent : CalculusRule := { rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution with
  id := "integration.rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent"
  conditions := [.ne (.var "n") (.int 0),
    .int (Toolkit.productExpression (.int 1) (Toolkit.powerExpression (.var "n") (.int (-1))))] }

private theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.conditions
      rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.body rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.result
      rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.integrals rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.substs := by
  intro env hcs t hF
  simp [rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent, rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn, hn1, hri1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.tanh_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.tanh (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.tanh_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.tanh (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_tanh_of_cosh_ne_zero fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.tanh_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * P.pow t n) *
    (I.fn UnaryOperation.cosh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (sh1 * ch1⁻¹) = z3 at *
  field_simp

theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent_holds_real : rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .real :=
  rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent_holds_complex : rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule001PowerOfLinearInTanhOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- The power shift needs its indicated denominator or inverse exponent, not a selection test. -/
def rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent : CalculusRule := { rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution with
  id := "integration.rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent"
  conditions := [.ne (.var "n") (.int 0),
    .int (Toolkit.productExpression (.int 1) (Toolkit.powerExpression (.var "n") (.int (-1))))] }

private theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.conditions
      rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.body rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.result
      rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.integrals rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.substs := by
  intro env hcs t hF
  simp [rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent, rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn, hn1, hri1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.coth_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.coth (c + d * x) :=
    ((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.coth_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.coth (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (Toolkit.hasDerivAt_coth_of_sinh_ne_zero fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.coth_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * P.pow t n) *
    (I.fn UnaryOperation.sinh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (ch1 * sh1⁻¹) = z3 at *
  field_simp

theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent_holds_real : rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .real :=
  rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent_holds_complex : rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_03_11Rule002PowerOfLinearInCothOfBinomialSubstitutionWithIntegerInverseExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
