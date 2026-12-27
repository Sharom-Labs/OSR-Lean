module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules086To087
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.conditions rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.body rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.result rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .sinh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H3, ⟨L.sinh_defined _, hp1.1⟩, L.sinh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.heads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.heads], fun E _ => rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.heads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting.heads], fun E _ => rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.conditions rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.body rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.result rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H3, ⟨L.cosh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.heads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.heads], fun E _ => rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.heads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting.heads], fun E _ => rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
