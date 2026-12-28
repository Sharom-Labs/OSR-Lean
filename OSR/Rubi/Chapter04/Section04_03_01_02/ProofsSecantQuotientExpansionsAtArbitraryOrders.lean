module

public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules022To026WithPowersOfSecAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules028To034AndVersion4_16Rules022To026OfSecPower
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders : CalculusRule := { rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate with
  id := "integration.rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:25"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.conditions rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.body rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.result
      rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have b0 : b ≠ 0 := by tauto
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_sub_ofNat u0, L.powDefined_sub_ofNat_iff]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (-(p * b ^ 2)) * h3

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_real : rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_real :
    let r := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_neg_one,
    RealFunctions.sec]

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_complex : rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_complex :
    let r := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, K.pow_neg_one,
    ComplexFunctions.sec, Complex.one_mem_slitPlane]

/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders : CalculusRule := { rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionNondegenerate with
  id := "integration.rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:25"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.conditions rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.body rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.result
      rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have b0 : b ≠ 0 := by tauto
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : d * I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have d0 : d ≠ 0 := left_ne_zero_of_mul u0
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_sub_ofNat u0, L.powDefined_sub_ofNat_iff]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (d * I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (-(p * b ^ 2)) * h3

theorem rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_real : rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .real :=
  rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_real :
    let r := rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionNondegenerate, rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_neg_one,
    RealFunctions.sec]

theorem rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_complex : rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_complex :
    let r := rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansionNondegenerate, rubi04_03_01_02Version4_16Rule025SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, K.pow_neg_one,
    ComplexFunctions.sec, Complex.one_mem_slitPlane]

/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders : CalculusRule := { rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion with
  id := "integration.rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:26"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.conditions rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.body rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.result
      rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_add_ofNat u0, L.powDefined_add_ofNat_iff]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (p * b ^ 2) * h3

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_real : rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_real :
    let r := rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_neg_one,
    RealFunctions.sec]

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_complex : rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_complex :
    let r := rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, K.pow_neg_one,
    ComplexFunctions.sec, Complex.one_mem_slitPlane]

/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders : CalculusRule := { rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansion with
  id := "integration.rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:26"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.conditions rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.body rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.result
      rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : d * I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have d0 : d ≠ 0 := left_ne_zero_of_mul u0
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_add_ofNat u0, L.powDefined_add_ofNat_iff]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (d * I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (p * b ^ 2) * h3

theorem rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_real : rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .real :=
  rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_real :
    let r := rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_neg_one,
    RealFunctions.sec]

theorem rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_complex : rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders_instance_complex :
    let r := rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansionAtArbitraryOrders, rubi04_03_01_02Version4_16Rule026SecPowerOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, K.pow_neg_one,
    ComplexFunctions.sec, Complex.one_mem_slitPlane]

/-- The written expansion or substitution without routing tests. -/
def rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders : CalculusRule := { rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewriting with
  id := "integration.rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:30"
  conditions := [] }

theorem rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders_holds_real : rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders.conditions
    rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders.body rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders.result
      rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders.integrals
  intro env hcs t hF
  simp [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders, rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hd, h1, h2⟩ := hF
  simp only [fc.sec_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (d * (FieldInterpretation.real.cos (e + f * x))⁻¹) m :=
    hd.mono fun x h => Section04.real_powDefined_mul_inv h
  have h3 : ∀ᶠ x in 𝓝 t, FieldInterpretation.real.fnDefined .sec (e + f * x) :=
    h1.mono fun x h => fc.sec_of _ (fc.tan_ne _ h)
  refine ⟨⟨⟨h1, h2⟩, ⟨h3, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨hd, h3, hn⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (d * (FieldInterpretation.real.cos (e + f * t))⁻¹) m = W at n1 ⊢
  field_simp

theorem rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders_instance_real :
    let r := rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewritingAtArbitraryRealOrders, rubi04_03_01_02Rule034CosPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_neg_one,
    RealFunctions.sec]

end OSR.Rubi
