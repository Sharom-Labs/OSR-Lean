module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules036To045
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.conditions rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.body rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.result rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  exact ⟨H6, H7, H8⟩

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.heads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.heads], fun E _ => rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.heads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated.heads], fun E _ => rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.conditions rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.body rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.result rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "G" [d + e * x]) (e := (k1 : 𝕜)) (r := I.ext.fn "G" [d + e
      * x] ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "H" [d + e * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "H" [d + e
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H5, ⟨H6, hp1.1⟩, H8, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
