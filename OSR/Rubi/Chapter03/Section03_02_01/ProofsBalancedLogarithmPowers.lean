module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.BalancedLogarithmPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

/-! # Reciprocals of balanced powers inside a logarithm

Replacing `v^mn` with `1/v^n` needs the opposite-exponent identity,
not integral orders or nonzero coefficients of the affines.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents : CalculusRule :=
  { rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
    id := "integration.rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:22"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)] }

private theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.result rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hw, ⟨⟨hu, hv⟩, hlog⟩, hpow⟩ := hF
  obtain ⟨hn, hi, he⟩ := balanced_log_reciprocal L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real balanced_log_real_reciprocal

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex balanced_log_complex_reciprocal

def rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents : CalculusRule :=
  { rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting with
    id := "integration.rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:6"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)] }

private theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.result rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hu, hv⟩, hlog⟩, hpow⟩ := hF
  obtain ⟨hn, hi, he⟩ := balanced_log_reciprocal L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real balanced_log_real_reciprocal

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex balanced_log_complex_reciprocal

def rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents : CalculusRule :=
  { rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
    id := "integration.rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:24"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)] }

private theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.result rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hw, ⟨⟨hu, hv⟩, hlog⟩, hpow⟩ := hF
  obtain ⟨hn, hi, he⟩ := balanced_log_reciprocal L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real balanced_log_real_reciprocal

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex balanced_log_complex_reciprocal

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_real :
    (∀ c ∈ rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real balancedLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update balancedLogSample "x" x) rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.one_rpow]

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_complex :
    (∀ c ∈ rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex balancedLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.varyingVariables (Function.update balancedLogSample "x" x) rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.one_cpow, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_real :
    (∀ c ∈ rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real balancedLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update balancedLogSample "x" x) rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.one_rpow]

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_complex :
    (∀ c ∈ rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex balancedLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.varyingVariables (Function.update balancedLogSample "x" x) rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.one_cpow, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_real :
    (∀ c ∈ rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real balancedLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update balancedLogSample "x" x) rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.one_rpow]

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_complex :
    (∀ c ∈ rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex balancedLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.varyingVariables (Function.update balancedLogSample "x" x) rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.one_cpow, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

end OSR.Rubi
