module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.2.2: integrands rewritten with integer powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, j, hj⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp : p = ((2 * j : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  have c0 := L.pow.ne_zero _ _ H1; have u0 := L.pow.ne_zero _ _ H2; have v0 := L.pow.ne_zero _ _ H3
  have sq := L.fn.sq (e + f * x)
  obtain ⟨d2, e2⟩ := L.pow_shift_int H2 j (q := m + p * 2⁻¹) (by rw [hj])
  obtain ⟨d3, e3⟩ := L.pow_shift_int H3 j (q := n + p * 2⁻¹) (by rw [hj])
  rw [e2, e3, hj, hp, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int]
  rw [hj] at d2 d3
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (c + d * I.sin (e + f * x)) n = Y
  have key : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = a * c * I.cos (e + f * x) ^ 2 := by
    have hb : b * d = -(a * c) := by
      rcases eq_or_ne b 0 with rfl | b0
      · have a0 : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2)
        subst a0
        ring
      · refine mul_left_cancel₀ b0 ?_
        linear_combination a * h1 - d * h2
    linear_combination I.sin (e + f * x) * h1 + I.sin (e + f * x) ^ 2 * hb - a * c * sq
  have hac : a * c ≠ 0 := fun h => mul_ne_zero u0 v0 (by rw [key, h, zero_mul])
  have a0 := left_ne_zero_of_mul hac; have cc := right_ne_zero_of_mul hac
  refine ⟨⟨d2, d3⟩, ⟨⟨L.pow.int_defined _ _ a0, L.pow.int_defined _ _ cc⟩, mul_ne_zero (zpow_ne_zero _ a0) (zpow_ne_zero _ cc)⟩, ?_⟩
  have hz := congrArg (· ^ j) key
  simp only [mul_zpow] at hz
  rw [zpow_mul, show (I.cos (e + f * x) ^ (2 : ℤ)) = I.cos (e + f * x) ^ 2 from zpow_ofNat _ 2]
  have a1 := zpow_ne_zero j a0; have c1 := zpow_ne_zero j cc
  clear key e2 e3
  generalize a + b * I.sin (e + f * x) = U at *
  generalize c + d * I.sin (e + f * x) = V at *
  field_simp
  linear_combination X * Y * hz

theorem rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h2, j, hj⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp : p = ((2 * j : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  have c0 := L.pow.ne_zero _ _ H1; have v0 := L.pow.ne_zero _ _ H3
  have sq := L.fn.sq (e + f * x)
  obtain ⟨d3, e3⟩ := L.pow_shift_int H3 j (q := m + p * 2⁻¹) (by rw [hj])
  have key : (a + -1 * b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) = a ^ 2 * I.cos (e + f * x) ^ 2 := by
    linear_combination I.sin (e + f * x) ^ 2 * h2 - a ^ 2 * sq
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact v0 (by rw [b0]; ring)
  have w0 : a + -1 * b * I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 c0))
  rw [e3, hj, hp, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int]
  rw [hj] at d3
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (d * I.sin (e + f * x)) n = Y at *
  refine ⟨⟨⟨H2, L.pow.int_defined _ _ w0⟩, d3⟩, ⟨L.pow.int_defined _ _ a0, zpow_ne_zero _ a0⟩, ?_⟩
  have hz := congrArg (· ^ j) key
  simp only [mul_zpow] at hz
  rw [zpow_mul, zpow_mul, show (I.cos (e + f * x) ^ (2 : ℤ)) = I.cos (e + f * x) ^ 2 from zpow_ofNat _ 2, show (a ^ (2 : ℤ)) = a ^ 2 from zpow_ofNat _ 2]
  have a1 := zpow_ne_zero j (pow_ne_zero 2 a0)
  clear key e3
  generalize a + -1 * b * I.sin (e + f * x) = W at *
  generalize a + b * I.sin (e + f * x) = U at *
  field_simp
  linear_combination X * Y * hz

theorem rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
