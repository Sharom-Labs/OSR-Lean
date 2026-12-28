module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRule079LinearTimesLinearInCosOverSquareOfLinearInCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules076To078WithPowersOfLinear -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules080To081OfXSquaredByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules082To084WithPowersOfX -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules085To086OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules087To088OfPowersOfTrigFunctionsAndXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules089To093ByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules096To098OfTwoSecsCscsOrTans -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules099To100OfTwoCotsAndOfLinearInCosAndSinOfFunction -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.7.9: rewrites of the integrand as a sum or a product, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule098TwoTansReduction_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule098TwoTansReduction.conditions rubi04_07_09Rule098TwoTansReduction.body rubi04_07_09Rule098TwoTansReduction.result rubi04_07_09Rule098TwoTansReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule098TwoTansReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule098TwoTansReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨hA, hB⟩ := hF
  have hA0 := L.fn.tan_ne _ hA
  have hB0 := L.fn.tan_ne _ hB
  have hd : d ≠ 0 := by
    rintro rfl
    exact h2 (by rw [show b = 0 from pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1)]; ring)
  refine ⟨⟨L.fn.sec_of _ hA0, L.fn.sec_of _ hB0⟩, ⟨hd, hd, hd⟩, ?_⟩
  have q := L.fn.sq (a + b * x)
  rw [L.fn.tan_eq, L.fn.tan_eq, L.fn.sec_eq, L.fn.sec_eq]
  rcases mul_eq_zero.1 (show (b - d) * (b + d) = 0 by linear_combination h1) with h | h
  · obtain rfl : b = d := by linear_combination h
    have e1 := L.fn.cos_add (a + b * x) (c - a)
    have e2 := L.fn.sin_add (a + b * x) (c - a)
    rw [show a + b * x + (c - a) = c + b * x by ring] at e1 e2
    rw [show (b * c + -1 * a * b) * b⁻¹ = c - a by field_simp; ring]
    generalize I.sin (a + b * x) = S at *
    generalize I.cos (a + b * x) = C at *
    generalize I.sin (c + b * x) = S' at *
    generalize I.cos (c + b * x) = C' at *
    generalize I.cos (c - a) = X at *
    generalize I.sin (c - a) = Y at *
    have e3 : C * C' + S * S' = X := by rw [e1, e2]; linear_combination X * q
    field_simp
    linear_combination -e3
  · obtain rfl : b = -d := by linear_combination h
    have e1 := L.fn.cos_add (a + -d * x) (c + d * x)
    rw [show a + -d * x + (c + d * x) = a + c by ring] at e1
    rw [show (-d * c + -1 * a * d) * d⁻¹ = -(a + c) by field_simp; ring, hneg, e1]
    generalize I.sin (a + -d * x) = S at *
    generalize I.cos (a + -d * x) = C at *
    generalize I.sin (c + d * x) = S' at *
    generalize I.cos (c + d * x) = C' at *
    field_simp
    ring

theorem rubi04_07_09Rule098TwoTansReduction_holds_real : rubi04_07_09Rule098TwoTansReduction.HoldsForAllExponents .real := rubi04_07_09Rule098TwoTansReduction_holds_of_laws InterpretationLaws.real Real.cos_neg

theorem rubi04_07_09Rule098TwoTansReduction_holds_complex : rubi04_07_09Rule098TwoTansReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule098TwoTansReduction_holds_of_laws InterpretationLaws.complex Complex.cos_neg

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule099TwoCotsReduction_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule099TwoCotsReduction.conditions rubi04_07_09Rule099TwoCotsReduction.body rubi04_07_09Rule099TwoCotsReduction.result rubi04_07_09Rule099TwoCotsReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule099TwoCotsReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule099TwoCotsReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨hA, hB⟩ := hF
  have hA0 := L.fn.cot_ne _ hA
  have hB0 := L.fn.cot_ne _ hB
  have hd : d ≠ 0 := by
    rintro rfl
    exact h2 (by rw [show b = 0 from pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1)]; ring)
  refine ⟨⟨L.fn.csc_of _ hA0, L.fn.csc_of _ hB0⟩, ⟨hd, hd⟩, ?_⟩
  have q := L.fn.sq (a + b * x)
  rw [L.fn.cot_eq, L.fn.cot_eq, L.fn.csc_eq, L.fn.csc_eq]
  rcases mul_eq_zero.1 (show (b - d) * (b + d) = 0 by linear_combination h1) with h | h
  · obtain rfl : b = d := by linear_combination h
    have e1 := L.fn.cos_add (a + b * x) (c - a)
    have e2 := L.fn.sin_add (a + b * x) (c - a)
    rw [show a + b * x + (c - a) = c + b * x by ring] at e1 e2
    rw [show (b * c + -1 * a * b) * b⁻¹ = c - a by field_simp; ring]
    generalize I.sin (a + b * x) = S at *
    generalize I.cos (a + b * x) = C at *
    generalize I.sin (c + b * x) = S' at *
    generalize I.cos (c + b * x) = C' at *
    generalize I.cos (c - a) = X at *
    generalize I.sin (c - a) = Y at *
    have e3 : C * C' + S * S' = X := by rw [e1, e2]; linear_combination X * q
    field_simp
    linear_combination -e3
  · obtain rfl : b = -d := by linear_combination h
    have e1 := L.fn.cos_add (a + -d * x) (c + d * x)
    rw [show a + -d * x + (c + d * x) = a + c by ring] at e1
    rw [show (-d * c + -1 * a * d) * d⁻¹ = -(a + c) by field_simp; ring, hneg, e1]
    generalize I.sin (a + -d * x) = S at *
    generalize I.cos (a + -d * x) = C at *
    generalize I.sin (c + d * x) = S' at *
    generalize I.cos (c + d * x) = C' at *
    field_simp
    ring

theorem rubi04_07_09Rule099TwoCotsReduction_holds_real : rubi04_07_09Rule099TwoCotsReduction.HoldsForAllExponents .real := rubi04_07_09Rule099TwoCotsReduction_holds_of_laws InterpretationLaws.real Real.cos_neg

theorem rubi04_07_09Rule099TwoCotsReduction_holds_complex : rubi04_07_09Rule099TwoCotsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule099TwoCotsReduction_holds_of_laws InterpretationLaws.complex Complex.cos_neg

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.conditions rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.body rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.result rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨j, hj⟩, h1⟩ := hc
  obtain ⟨⟨hA, hP⟩, hT, hQ⟩ := hF
  have hT0 := L.fn.tan_ne _ hT
  obtain rfl : m = ((2 * j + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  obtain rfl : n = ((-(2 * j + 1) : ℤ) : 𝕜) := by push_cast at h1 ⊢; linear_combination h1
  have hB := L.pow.ne_zero _ _ hQ
  have e : a * I.cos v + b * I.sin v = I.cos v * (a + b * I.tan v) := by rw [L.fn.tan_eq]; field_simp
  have q1 := L.pow_eq_of_zpow_eq (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) (mul_ne_zero hT0 hB) rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) hB rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := ((2 * j + 1 : ℤ) : 𝕜)) (2 * j + 1) (L.pow.ne_zero _ _ hP) rfl rfl
  rw [e]
  refine ⟨q1.1, ?_⟩
  rw [q1.2, q2.2, q3.2, L.fn.sec_eq, mul_zpow, inv_zpow, zpow_neg (I.cos v)]

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_real : rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.HoldsForAllExponents .real := rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_off_all_cuts : rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.HoldsOffAllCuts .complex := rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.conditions rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.body rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.result rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨j, hj⟩, h1⟩ := hc
  obtain ⟨⟨hA, hP⟩, hT, hQ⟩ := hF
  have hT0 := L.fn.cot_ne _ hT
  obtain rfl : m = ((2 * j + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  obtain rfl : n = ((-(2 * j + 1) : ℤ) : 𝕜) := by push_cast at h1 ⊢; linear_combination h1
  have hB := L.pow.ne_zero _ _ hQ
  have e : b * I.cos v + a * I.sin v = I.sin v * (a + b * I.fn .cot v) := by rw [L.fn.cot_eq]; field_simp; ring
  have q1 := L.pow_eq_of_zpow_eq (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) (mul_ne_zero hT0 hB) rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) hB rfl rfl
  have q3 := L.pow_eq_of_zpow_eq (e := ((2 * j + 1 : ℤ) : 𝕜)) (2 * j + 1) (L.pow.ne_zero _ _ hP) rfl rfl
  rw [e]
  refine ⟨q1.1, ?_⟩
  rw [q1.2, q2.2, q3.2, L.fn.csc_eq, mul_zpow, inv_zpow, zpow_neg (I.sin v)]

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_real : rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.HoldsForAllExponents .real := rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_off_all_cuts : rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.HoldsOffAllCuts .complex := rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
