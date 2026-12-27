module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule008TwoPowersOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule018TwoPowersOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule019TwoPowersOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule022TwoPowersOfLinearInSinTimesLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules002To004WithPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules006To007OfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules010To012OfTwoPowersOfLinearInSinAndLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules013To017OfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules020To021WithPowersOfLinearInSinByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules024To025OfTwoPowersOfLinearInSinAndLinearInSinByReduction -- shake: keep (proof discovery)

@[expose] public section

/-! # Rubi section 4.1.3.1: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.body rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  have hSC := L.root_sq _ hC
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = T at *
  generalize I.sin (e + f * x) = s at *
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 (hSA.trans (by rw [b0]; ring)))
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2))
  have c0 : c ≠ 0 := by
    rintro rfl
    have d0 : d = 0 := (mul_eq_zero.1 (show a * d = 0 by linear_combination h1)).resolve_left a0
    exact C0 (pow_eq_zero_iff two_ne_zero |>.1 (hSC.trans (by rw [d0]; ring)))
  have d0 : d ≠ 0 := by
    rintro rfl
    exact c0 ((mul_eq_zero.1 (show b * c = 0 by linear_combination h1)).resolve_left b0)
  have n1 : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) b0
  have n2 : 2 * c * d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c0) d0
  refine ⟨⟨⟨hA, hC, C0⟩, hC, hA, A0⟩, ⟨n1, n2⟩, ?_⟩
  have key : (A * b + a * B) * (2 * a * b)⁻¹ * (a + b * s) + (B * c + A * d) * (2 * c * d)⁻¹ * (c + d * s) - (A + B * s) =
      (A * s * b * d + B * a * c) * (b * c + a * d) * (2 * a * b * c * d)⁻¹ := by field_simp; ring
  rw [h1, mul_zero, zero_mul, sub_eq_zero] at key
  rw [← key, ← hSA, ← hSC]
  generalize (2 * a * b)⁻¹ = X
  generalize (2 * c * d)⁻¹ = Y
  field_simp

theorem rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.body rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨-, h2, -⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  have hSC := L.root_sq _ hC
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = T at *
  generalize I.sin (e + f * x) = s at *
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 (hSA.trans (by rw [b0]; ring)))
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2))
  refine ⟨⟨⟨⟨hA, hC⟩, h0⟩, hA, hC, C0⟩, ⟨b0, b0⟩, ?_⟩
  have key : (A * b + -1 * a * B) * b⁻¹ + B * b⁻¹ * (a + b * s) = A + B * s := by field_simp; ring
  rw [← key, ← hSA]
  generalize b⁻¹ = X
  field_simp

theorem rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨h1, -, -⟩ := hc
  obtain ⟨hA, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.sin (e + f * x) = s at *
  refine ⟨⟨⟨hA, A0⟩, hA, C0⟩, ⟨h1, h1⟩, ?_⟩
  have key : (A * b + -1 * a * B) * (c + d * s) + (B * c + -1 * A * d) * (a + b * s) = (A + B * s) * (b * c + -1 * a * d) := by ring
  rw [← hSA] at key
  generalize b * c + -1 * a * d = N at *
  generalize c + d * s = D at *
  have N0 : N ≠ 0 := h1
  have D0 : D ≠ 0 := C0
  field_simp
  linear_combination key

theorem rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule020LinearInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
