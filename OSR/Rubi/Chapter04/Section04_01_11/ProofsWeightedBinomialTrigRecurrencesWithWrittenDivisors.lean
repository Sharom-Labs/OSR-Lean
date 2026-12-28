module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Binomial and monomial powers times sine or cosine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction with
  id := "integration.rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:15"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.conditions rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.body rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.result rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H5, H6, H7⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H6
  have hx1 := L.pow_ne H6
  have hp1 := And.intro H6 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H7 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H6
  have hnegv := L.pow_neg H6
  have ep : -1 * n = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := L.alg.add x m (-n) H5 hneg
  have hp2 := L.shift (e := m + -n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1 1 hp5.1 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hp5.2, hnegv])
  have epWeighted : m + -n + 1 + -1 = m + -n := by ring
  simp only [ep, epWeighted, hp2.2, hp5.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  rw [ep'']

  generalize P.pow (a + b * X2) p = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_holds_real : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_holds_complex : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReductionWithWrittenDivisors, rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The three nonzero factors in the written integration-by-parts divisor. -/
def rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction with
  id := "integration.rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:16"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

set_option maxHeartbeats 500000 in
theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.conditions rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.body rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.result rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hbn, hp⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hb, hn⟩ := mul_ne_zero_iff.mp hbn

  obtain ⟨H5, H6, H7⟩ := hF
  have hn4 := hc
  have hx2 := L.pow.ne_zero _ _ H6
  have hx1 := L.pow_ne H6
  have hp1 := And.intro H6 (rfl : P.pow x n = P.pow x n)
  have hp4 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hp7 := L.shift (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n))
    1 1 H7 rfl (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hneg := L.pow_neg_defined H6
  have hnegv := L.pow_neg H6
  have ep : -1 * n = -n := by ring
  have ep'' : p + 1 + -1 = p := by ring
  have hp5 := L.alg.add x m (-n) H5 hneg
  have hp2 := L.shift (e := m + -n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1 1 hp5.1 rfl
    (by push_cast; ring) (by rw [zpow_one, zpow_one, hp5.2, hnegv])
  have epWeighted : m + -n + 1 + -1 = m + -n := by ring
  simp only [ep, epWeighted, hp2.2, hp5.2, hnegv, hp4.2, hp7.2]
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  rw [ep'']

  generalize P.pow (a + b * X2) p = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_real : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_complex : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "n" then 1 / 2 else if s = "p" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
