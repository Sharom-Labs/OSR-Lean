module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRule009AndUnreleasedRule057
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.3.2.1: integrands rewritten by an identity -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.conditions rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.body rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.result rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, R0⟩ := hc
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  have two : (2 : 𝕜) * I.root (a ^ 2 + b ^ 2) 2 ≠ 0 := mul_ne_zero two_ne_zero R0
  refine ⟨⟨⟨⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨⟨h1, two⟩, h1, two⟩, ?_⟩
  field_simp
  ring

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_real : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .real := rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_off_all_cuts : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion.HoldsOffAllCuts .complex := rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.conditions rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.body rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.result rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, R0⟩ := hc
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  have two : (2 : 𝕜) * I.root (a ^ 2 + b ^ 2) 2 ≠ 0 := mul_ne_zero two_ne_zero R0
  refine ⟨⟨⟨⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨⟨h1, two⟩, h1, two⟩, ?_⟩
  field_simp
  ring

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_real : rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .real := rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_off_all_cuts : rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.HoldsOffAllCuts .complex := rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
