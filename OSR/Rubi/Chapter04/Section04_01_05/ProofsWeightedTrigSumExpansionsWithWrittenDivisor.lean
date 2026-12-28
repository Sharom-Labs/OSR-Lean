module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Expansions of weighted trig sums using the written divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor : CalculusRule := { rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion with
  id := "integration.rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:41"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.conditions rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.body rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.result
      rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul, ← sub_eq_add_neg] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.powDefined_sub_one_iff, L.pow_sub_one C0, L.pow_sub_one S0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p * q * a * b) * h1

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_holds_real : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_instance_real :
    let r := rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor
    let env : String → ℝ := fun s =>
      if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_holds_complex : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor_instance_complex :
    let r := rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor
    let env : String → ℂ := fun s =>
      if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor : CalculusRule := { rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion with
  id := "integration.rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:43"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.conditions rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.body rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.result
      rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul, ← sub_eq_add_neg] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have u0 := L.pow.ne_zero _ _ hu
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.powDefined_sub_one_iff, L.pow_sub_one C0, L.pow_sub_one S0, L.powDefined_add_one_iff,
    L.pow_add_one u0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p' at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) p = r at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p' * q * r * a * b) * h1

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_holds_real : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_instance_real :
    let r := rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor
    let env : String → ℝ := fun s =>
      if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_holds_complex : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor_instance_complex :
    let r := rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor
    let env : String → ℂ := fun s =>
      if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisor, rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
