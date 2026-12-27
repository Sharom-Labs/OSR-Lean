module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # The quartic binomial recurrence with arbitrary exponents -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The two written denominators require `b ≠ 0` and `m ≠ 4`. The
powers of `x` only differ by integer shifts; `m` need not be integral. -/
def rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction with
  id := "integration.rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:22"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "m") (.int 4)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.conditions rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.body rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.result rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions, rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hm⟩ := hc
  obtain ⟨hx, hQ, hQ5⟩ := hF
  have hx0 := L.pow.ne_zero _ _ hx
  have hmd : m + -1 * 4 ≠ 0 := fun h => hm (by linear_combination h)
  have hQd := hQ.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hQ0 := L.pow.ne_zero _ _ hQd
  have hx3 := L.pow_shift_int hx (-3) (show m + -1 * 3 = m + ((-3 : ℤ) : 𝕜) by push_cast; ring)
  have hx4 := L.pow_shift_int hx (-4) (show m + -1 * 4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring)
  have hx31 := L.pow_shift_int hx (-4) (show m + -1 * 3 + -1 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring)
  have hQ1 := L.pow_shift_int hQd (-1) (show 1 * (4 : 𝕜)⁻¹ = 5 * 4⁻¹ + ((-1 : ℤ) : 𝕜) by push_cast; ring)
  have hQ11 := L.pow_shift_int hQd (-2) (show 1 * (4 : 𝕜)⁻¹ + -1 = 5 * 4⁻¹ + ((-2 : ℤ) : 𝕜) by push_cast; ring)
  simp only [hx3.2, hx4.2, hx31.2, hQ1.2, hQ11.2, zpow_neg, zpow_ofNat, pow_one]
  have hd := mul_ne_zero hb hmd
  have hp := mul_ne_zero hQ5 (inv_ne_zero hQ0)
  refine ⟨⟨hx4.1, Or.inr hQd, hQ5⟩, ⟨⟨hx3.1, Or.inr hQ1.1, mul_ne_zero hd hp⟩, hd⟩, ?_⟩
  generalize P.pow x m = M
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = Q at *
  generalize eD : m + -1 * 4 = D at *
  generalize eB : a + b * x ^ 4 = B at *
  field_simp
  subst eD eB
  ring

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
