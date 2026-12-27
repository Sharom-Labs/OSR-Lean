module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules011To017ByReduction
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1122r8` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #8: raising `p` by 1. -/
def rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:8"
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws I P K)

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.body rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.result rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients]))
    (rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws L O)

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
