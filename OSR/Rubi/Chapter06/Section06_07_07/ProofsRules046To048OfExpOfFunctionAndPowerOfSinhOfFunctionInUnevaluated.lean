module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules046To048
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule046ExpOfFunctionTimesPowerOfSinhOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule047ExpOfFunctionTimesPowerOfCoshOfFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.conditions rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.body rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.result rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "m" = m, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1⟩ := hc
  obtain ⟨⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k1 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .cosh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H2, H3⟩, ⟨⟨H7, L.sinh_defined _⟩, hp1.1⟩, ⟨H7, L.cosh_defined _⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.heads], fun E _ => rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
