module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated.heads rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated.heads rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule162FunctionTimesPowerOfLinearInArctanhUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated.heads rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated.heads rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule163FunctionTimesPowerOfLinearInArccothUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads], fun E _ => rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads], fun E _ => rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.conditions rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.body rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.result rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.heads rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.heads], fun E _ => rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.heads rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.heads], fun E _ => rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
