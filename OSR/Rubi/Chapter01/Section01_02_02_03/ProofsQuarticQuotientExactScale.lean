module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expanding a quartic power over a quadratic binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the domain of the written scale and the square root is required. -/
def rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:70"
  conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.body rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.result
      rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hg2 : e ≠ 0 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  ring

theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Only the domain of the written scale and the square root is required. -/
def rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:71"
  conditions := [.ne (.var "e") (.int 0)] }

theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.body rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.result
      rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hg2 : e ≠ 0 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  ring

theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
