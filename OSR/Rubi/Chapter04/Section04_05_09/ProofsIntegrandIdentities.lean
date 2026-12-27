module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter04.Section04_05_09.Lemmas.DoubledExponents -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule001PowerOfTrinomialInSecRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule002PowerOfTrinomialInCscRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule011SecPowerTimesPowerOfTrinomialInSecRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_09.ProofsRule012CscPowerTimesPowerOfTrinomialInCscRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_09.ProofsRules021To022WithPowersOfLinearInCscOrSecAndQuadraticInCscOrSecByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.5.9: integrands rewritten by an identity -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.conditions rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.body rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.result rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hb, ⟨k, rfl⟩, -, -, -, -, -, c0, -⟩ := hc
  obtain ⟨H0, -, H1⟩ := hF
  have u0 := L.pow.ne_zero _ _ H1
  generalize I.fn .sec (d + e * x) = u at *
  have key : (b + 2 * c * u) ^ 2 = 4 * c * (a + b * u + c * u ^ 2) := by linear_combination hb
  have f0 : (4 : 𝕜) ≠ 0 := by norm_num
  have w0 : b + 2 * c * u ≠ 0 := fun h => mul_ne_zero (mul_ne_zero f0 c0) u0 (by rw [← key, h]; ring)
  rw [show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring]
  simp only [L.pow.pow_int]
  have h4 := zpow_ne_zero k f0
  have hk := zpow_ne_zero k c0
  refine ⟨⟨H0, H0, L.pow.int_defined _ _ w0⟩, ⟨⟨L.pow.int_defined _ _ f0, L.pow.int_defined _ _ c0⟩, mul_ne_zero h4 hk⟩, ?_⟩
  rw [zpow_mul, show (b + 2 * c * u) ^ (2 : ℤ) = (b + 2 * c * u) ^ 2 from zpow_ofNat _ 2, key, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_real : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.HoldsForAllExponents .real := rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_complex : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.conditions rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.body rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.result rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hb, ⟨k, rfl⟩, -, -, -, -, -, c0, -⟩ := hc
  obtain ⟨H0, -, H1⟩ := hF
  have u0 := L.pow.ne_zero _ _ H1
  generalize I.fn .csc (d + e * x) = u at *
  have key : (b + 2 * c * u) ^ 2 = 4 * c * (a + b * u + c * u ^ 2) := by linear_combination hb
  have f0 : (4 : 𝕜) ≠ 0 := by norm_num
  have w0 : b + 2 * c * u ≠ 0 := fun h => mul_ne_zero (mul_ne_zero f0 c0) u0 (by rw [← key, h]; ring)
  rw [show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring]
  simp only [L.pow.pow_int]
  have h4 := zpow_ne_zero k f0
  have hk := zpow_ne_zero k c0
  refine ⟨⟨H0, H0, L.pow.int_defined _ _ w0⟩, ⟨⟨L.pow.int_defined _ _ f0, L.pow.int_defined _ _ c0⟩, mul_ne_zero h4 hk⟩, ?_⟩
  rw [zpow_mul, show (b + 2 * c * u) ^ (2 : ℤ) = (b + 2 * c * u) ^ 2 from zpow_ofNat _ 2, key, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_real : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.HoldsForAllExponents .real := rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_complex : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
