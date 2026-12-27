module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules005To022AndUnreleasedRules033To034AndVersion4_16Rules009To016
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => H4 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H3, hn1⟩, H3, H4⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2), mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H4 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H4 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H3, hn1⟩, H3, H4⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2), mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H4 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
