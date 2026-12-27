module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.conditions rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.body rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.result rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
    env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := -1 * n + 1) (r := (P.pow x n)⁻¹ * x) (-1) 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := -1 * n + 1 + -1) (r := (P.pow x n)⁻¹) (-1) 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hp6 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1)
      (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) p * (b * P.pow x n + c * P.pow x n ^ 2))
      1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1 + -1)
      (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp6.2, hp7.2, and_true]
  have hD : n * (2 * p + 1) + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  refine ⟨⟨⟨hp2.1, ⟨H4, hp1.1⟩, hp6.1⟩, mul_ne_zero H1 hD⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := L.pow_ne H4
  have hx2 : x ≠ 0 := L.pow.ne_zero _ _ H4
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) p = X2 at *
  generalize eD1 : n * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination X2 * hq1

theorem rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_real : rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.HoldsForAllExponents .real := (rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_complex : rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
