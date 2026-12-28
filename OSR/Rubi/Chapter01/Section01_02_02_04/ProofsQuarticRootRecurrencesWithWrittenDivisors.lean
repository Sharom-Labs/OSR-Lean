module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules085To100OfXPowerOverQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quartic root recurrences with only the written divisor tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the order of the existing monomial and keep the three written divisor factors. -/
def rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction with
  id := "integration.rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:67"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3))) (.int 0)] }

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.conditions rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.body rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.result rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors, rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc, he, hm⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hx := L.pow.ne_zero _ _ H8
  have hp2 := L.shift (v := x) (e := m + -1 * 5) (r := P.pow x m * (x ^ 5)⁻¹)
    1 (-5) H8 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1 * 5 + -1) (r := P.pow x m * (x ^ 6)⁻¹)
    1 (-6) H8 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1 * 6) (r := P.pow x m * (x ^ 6)⁻¹)
    1 (-6) H8 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hn2 : c * e * (m + -1 * 3) ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hm
  have hn3 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H10 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H9 hn3
  have hn5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H9, H10⟩, ⟨⟨⟨⟨hp2.1, H9⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H10
      (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize P.pow x m = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : m + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule097XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Shift the order of the existing monomial and keep the three written divisor factors. -/
def rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction with
  id := "integration.rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:68"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3))) (.int 0)] }

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.conditions rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.body rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.result rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors, rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hc, he, hm⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hx := L.pow.ne_zero _ _ H6
  have hp2 := L.shift (v := x) (e := m + -1 * 5) (r := P.pow x m * (x ^ 5)⁻¹)
    1 (-5) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1 * 5 + -1) (r := P.pow x m * (x ^ 6)⁻¹)
    1 (-6) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1 * 6) (r := P.pow x m * (x ^ 6)⁻¹)
    1 (-6) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hn2 : c * e * (m + -1 * 3) ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hm
  have hn3 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H7 hn3
  have hn5 : a + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H7, H8⟩, ⟨⟨⟨⟨hp2.1, H7⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize P.pow x m = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : m + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule098XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex
end OSR.Rubi
