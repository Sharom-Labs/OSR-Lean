module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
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

section
variable {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I}

private theorem reciprocal_power (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹)
    {u n mn : K} (h : n + mn = 0) (hd : P.powDefined u mn) :
    P.powDefined u n ∧ P.pow u n ≠ 0 ∧
      P.pow u mn = (P.pow u n)⁻¹ := by
  have hm : mn = -n := eq_neg_of_add_eq_zero_right h
  subst mn
  obtain ⟨hp, he⟩ := negPow u n hd
  exact ⟨hp, L.pow_ne hp, he⟩

end

private theorem real_reciprocal_power (u n : ℝ) (h : PowerExtension.real.powDefined u (-n)) :
    PowerExtension.real.powDefined u n ∧ PowerExtension.real.pow u (-n) = (PowerExtension.real.pow u n)⁻¹ := by
  rcases h with hu | ⟨hu, k, hk⟩
  · exact ⟨Or.inl hu, Real.rpow_neg hu.le n⟩
  · have hn : n = ((-k : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨Or.inr ⟨hu, -k, hn⟩, by rw [show PowerExtension.real.pow u (-n) = u ^ (-n) from rfl, hk, show PowerExtension.real.pow u n = u ^ n from rfl, hn]; simp only [Real.rpow_intCast, zpow_neg, inv_inv]⟩

private theorem complex_reciprocal_power (u n : ℂ) (h : PowerExtension.complex.powDefined u (-n)) :
    PowerExtension.complex.powDefined u n ∧ PowerExtension.complex.pow u (-n) = (PowerExtension.complex.pow u n)⁻¹ := by
  refine ⟨?_, Complex.cpow_neg u n⟩
  rcases h with hu | ⟨hu, k, hk⟩
  · exact Or.inl hu
  · exact Or.inr ⟨hu, -k, by push_cast; linear_combination -hk⟩

/-- A half order with all affine slopes zero; every base and log argument is one. -/
def balancedLogSample {K : Type} [Field K] (s : String) : K :=
  if s = "n" then 1 / 2 else if s = "mn" then -(1 / 2)
  else if s ∈ (["b", "d", "g", "i", "u1", "v1", "w1", "y1"] : List String) then 0 else 1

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
  obtain ⟨hn, hi, he⟩ := reciprocal_power L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real real_reciprocal_power

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex complex_reciprocal_power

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
  obtain ⟨hn, hi, he⟩ := reciprocal_power L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real real_reciprocal_power

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex complex_reciprocal_power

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
  obtain ⟨hn, hi, he⟩ := reciprocal_power L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real real_reciprocal_power

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex complex_reciprocal_power

def rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents : CalculusRule :=
  { rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
    id := "integration.rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:12"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)] }

private theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.result rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hw, ⟨⟨hu, hv⟩, hlog⟩, hpow⟩ := hF
  obtain ⟨hn, hi, he⟩ := reciprocal_power L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real real_reciprocal_power

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex complex_reciprocal_power

def rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents : CalculusRule :=
  { rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
    id := "integration.rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:14"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)] }

private theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.result rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hw, ⟨⟨hu, hv⟩, hlog⟩, hpow⟩ := hF
  obtain ⟨hn, hi, he⟩ := reciprocal_power L negPow hc hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one, Int.cast_one] at ⊢
  rw [he] at hlog hpow ⊢
  exact ⟨⟨hw, ⟨⟨hu, hn, hi⟩, hlog⟩, hpow⟩, rfl⟩

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_real : rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .real :=
  rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.real real_reciprocal_power

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_holds_complex : rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_of_laws InterpretationLaws.complex complex_reciprocal_power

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

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_real :
    (∀ c ∈ rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real balancedLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update balancedLogSample "x" x) rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.one_rpow]

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_complex :
    (∀ c ∈ rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex balancedLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.varyingVariables (Function.update balancedLogSample "x" x) rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.one_cpow, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_real :
    (∀ c ∈ rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real balancedLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update balancedLogSample "x" x) rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, Real.one_rpow]

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents_instance_complex :
    (∀ c ∈ rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex balancedLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.varyingVariables (Function.update balancedLogSample "x" x) rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents.body := by
  refine ⟨?_, Eventually.of_forall fun x => ?_⟩ <;>
    norm_num [rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithBalancedExponents, rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, balancedLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      PowerExtension.complex, PrincipalDomain.complex, Complex.one_cpow, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]


end OSR.Rubi
