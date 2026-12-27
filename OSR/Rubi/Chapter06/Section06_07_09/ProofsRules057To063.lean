module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules057To063
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated.heads rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated.heads rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule057TwoPowersOfSinhOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated.heads rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated.heads rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule058TwoPowersOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule062PowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.conditions rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.body rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.result rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .sinh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.sinh_defined _⟩, hp2.1⟩, ⟨H5, L.sinh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.heads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.heads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.conditions rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.body rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.result rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .cosh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .cosh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.cosh_defined _⟩, hp2.1⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.heads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.heads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.conditions rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.body rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.result rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .cosh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.sinh_defined _⟩, hp2.1⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
