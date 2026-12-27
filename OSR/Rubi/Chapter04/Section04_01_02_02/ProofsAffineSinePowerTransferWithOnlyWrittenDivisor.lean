module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Transferring a linear sine factor between arbitrary powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written reduction with just the formula equations and denominator guards. -/
def rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision with
  id := "integration.rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.body rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.result
      rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions, rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.cosinePowerTimesLinearInSinePowers,
    Toolkit.powerPOfGTimesCosine, Toolkit.exponentPlusOne, Toolkit.exponentMinusOne,
    Toolkit.linearRemainderCombinationOfIntegrals, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 : d ≠ 0 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_g : g ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivisionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
