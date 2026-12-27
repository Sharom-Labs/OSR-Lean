module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Linear numerators over powers of quadratics -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:4"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H4, H5, hn1⟩ := hc
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p *
      (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow
      (a + b * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  have hn3 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hp1.1, ⟨⟨hn2, hp1.1⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions : CalculusRule := { rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with
  id := "integration.rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:12"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.conditions
        rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.body rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.result
        rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H4, H5, hn1⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p *
      (a + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow
      (a + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  have hn3 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hp1.1, ⟨⟨hn2, hp1.1⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_real : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_complex : rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
