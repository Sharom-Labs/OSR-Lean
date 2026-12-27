module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Trinomial reductions by addition of exponents -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A sum of three independently defined powers can use any integer coefficients,
without requiring the exponents themselves to be integers. -/
private theorem shift_three_powers [CharZero 𝕜] (L : InterpretationLaws I P)
    {x m q n e w : 𝕜} (i j k l : ℤ)
    (hm : P.powDefined x m) (hq : P.powDefined x q) (hn : P.powDefined x n)
    (he : e = i * m + j * q + (k * n + l))
    (hw : (P.pow x m ^ i * P.pow x q ^ j) * (P.pow x n ^ k * x ^ l) = w) :
    P.powDefined x e ∧ P.pow x e = w := by
  obtain ⟨d, v⟩ := L.pow_eq_of_two_exponent_integer_shift (e := i * m + j * q) (r := P.pow x m ^ i * P.pow x q ^ j) i j 0 hm hq rfl
    (by push_cast; ring) (by simp)
  obtain ⟨d', v'⟩ := L.shift (e := k * n + l) k l hn rfl rfl rfl
  rw [he]
  obtain ⟨hd, hv⟩ := L.alg.add _ _ _ d d'
  exact ⟨hd, hv.trans (by rw [v, v', hw])⟩

/-- RUBI 1.2.4.2 #13: the same reduction with no integrality test on the middle exponent. -/
def rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent : CalculusRule := { rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction with
  id := "integration.rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent"
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.result rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * (P.pow x n) ^ 2) (-1) 2 0 H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp3 := shift_three_powers L (e := m + -1 * 2 * n + q + 1) (w := P.pow x m * P.pow x q * (((P.pow x n) ^ 2)⁻¹ * x)) 1 1 (-2) 1 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp5 := shift_three_powers L (e := m + -1 * 2 * n + q + 1 + -1) (w := P.pow x m * P.pow x q * ((P.pow x n) ^ 2)⁻¹) 1 1 (-2) 0 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1 * q + -1) (r := (P.pow x q)⁻¹ * (P.pow x n * x⁻¹)) (-1) 1 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (e := q + -1) (r := P.pow x q * x⁻¹) 1 0 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1) (r := P.pow x n * x⁻¹) 0 1 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((P.pow x n) ^ 2 * x⁻¹)) (-1) 2 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp10 := shift_three_powers L (e := m + -1 * 2 * n + q) (w := P.pow x m * P.pow x q * ((P.pow x n) ^ 2)⁻¹) 1 1 (-2) 0 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true] at H8 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp12 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp11.2, hp12.2, and_true]
  have hn1 : q - n ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - n) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H3)
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H5, H6⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H5, H6⟩, hp2.1⟩, hp11.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_real : rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .real := rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_complex : rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.4.2 #16: the same reduction with no integrality test on the middle exponent. -/
def rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent : CalculusRule := { rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction with
  id := "integration.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent"
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.result rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * (P.pow x n) ^ 2) (-1) 2 0 H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp3 := shift_three_powers L (e := m + -1 * 2 * n + q + 1) (w := P.pow x q * P.pow x m * (((P.pow x n) ^ 2)⁻¹ * x)) 1 1 (-2) 1 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp4 := shift_three_powers L (e := m + -1 * 2 * n + q + 1 + -1) (w := P.pow x q * P.pow x m * ((P.pow x n) ^ 2)⁻¹) 1 1 (-2) 0 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (e := q + -1) (r := P.pow x q * x⁻¹) 1 0 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1) (r := P.pow x n * x⁻¹) 0 1 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((P.pow x n) ^ 2 * x⁻¹)) (-1) 2 (-1) H5 H6 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp8 := shift_three_powers L (e := m + -1 * n + q) (w := P.pow x q * P.pow x m * (P.pow x n)⁻¹) 1 1 (-1) 0 H4 H5 H6
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, and_true] at H8 ⊢
  have hp9 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp9.2, hp10.2, and_true]
  refine ⟨⟨hp8.1, ⟨⟨H5, H6⟩, hp2.1⟩, H8⟩, ⟨⟨⟨hp3.1, ⟨⟨H5, H6⟩, hp2.1⟩, hp9.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x q = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X1 + b * X3 + c * (X1⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  linear_combination X2 * X4 * (X1 * X3 * b + X1 ^ 2 * a + X3 ^ 2 * c) * hq1

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_real : rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .real := rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_complex : rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.4.2 #18: the same reduction with no integrality test on the middle exponent. -/
def rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent : CalculusRule := { rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction with
  id := "integration.rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent"
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.result rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹ * (P.pow x n) ^ 2) (-1) 2 0 H4 H5 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp3 := shift_three_powers L (e := m + -1 * 2 * n + q + 1) (w := P.pow x m * P.pow x q * (((P.pow x n) ^ 2)⁻¹ * x)) 1 1 (-2) 1 H3 H4 H5
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp4 := shift_three_powers L (e := m + -1 * 2 * n + q + 1 + -1) (w := P.pow x m * P.pow x q * ((P.pow x n) ^ 2)⁻¹) 1 1 (-2) 0 H3 H4 H5
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (e := q + -1) (r := P.pow x q * x⁻¹) 1 0 (-1) H4 H5 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1) (r := P.pow x n * x⁻¹) 0 1 (-1) H4 H5 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * ((P.pow x n) ^ 2 * x⁻¹)) (-1) 2 (-1) H4 H5 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp8 := shift_three_powers L (e := m + -1 * 2 * (n + -1 * q)) (w := P.pow x m * P.pow x q ^ 2 * ((P.pow x n) ^ 2)⁻¹) 1 2 (-2) 0 H3 H4 H5
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (e := n + -1 * q) (r := (P.pow x q)⁻¹ * P.pow x n) (-1) 1 0 H4 H5 rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat, mul_comm, mul_left_comm])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true] at H7 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * (P.pow x n) ^ 2)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp10.2, hp11.2, and_true]
  have hn1 : -m + p * q - 2 * p * n - 1 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn2 : c * (m + p * q + 2 * (n + -1 * q) * p + 1) ≠ 0 := by
    rw [show c * (m + p * q + 2 * (n + -1 * q) * p + 1) = (-1) * c * (-m + p * q - 2 * p * n - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H4, H5⟩, hp2.1⟩, H7⟩, ⟨⟨⟨hp3.1, ⟨⟨H4, H5⟩, hp2.1⟩, hp10.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H4)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : m + p * q + 2 * (n + -1 * q) * p + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 2 * (n + -1 * q) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_real : rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .real := rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_complex : rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_holds_of_laws InterpretationLaws.complex


/-- The same parameters meet all three weakened ranges, at `x = 1`. -/
private def trinomialSample {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "m" | "q" => 0
  | "n" => 2⁻¹
  | _ => 1

private theorem trinomial_sample_outside_integer_guard [CharZero 𝕜] :
    ¬ ConditionHolds I P (trinomialSample : String → 𝕜) (.int (.var "n")) := by
  rintro ⟨_, k, hk⟩
  exact (one_half_ne_int (𝕜 := 𝕜) k) (by simpa [exprValue, trinomialSample, div_eq_mul_inv] using hk)

private theorem trinomial_sample_body [CharZero 𝕜] (L : InterpretationLaws I P)
    (hd : P.powDefined 1 2⁻¹) (hv : P.pow 1 2⁻¹ = 1) :
    let r := rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent
    TermIsDefined I P trinomialSample r.body := by
  have hd0 : P.powDefined 1 0 := by simpa using L.pow.int_defined 1 0 (one_ne_zero' 𝕜)
  have hd1 : P.powDefined 1 1 := by simpa using L.pow.int_defined 1 1 (one_ne_zero' 𝕜)
  have hv0 : P.pow 1 0 = 1 := by simpa using L.pow.pow_int 1 0
  have hv1 : P.pow 1 1 = 1 := by simpa using L.pow.pow_int 1 1
  have hd3 : P.powDefined (1 + 1 + 1) 1 := by
    norm_num
    exact_mod_cast L.pow.int_defined 3 1 (by norm_num : (3 : 𝕜) ≠ 0)
  simp [rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent,
    rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReduction, TermIsDefined, exprValue,
    trinomialSample, hd, hd0, hd1, hv0, hv1, hv, hd3]

private theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample [CharZero 𝕜] (L : InterpretationLaws I P)
    (hd : P.powDefined 1 2⁻¹) (hv : P.pow 1 2⁻¹ = 1) :
    AllConditionsHold I P trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds I P trinomialSample (.int (.var "n")) ∧
      TermIsDefined I P trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body := by
  refine ⟨?_, trinomial_sample_outside_integer_guard, trinomial_sample_body L hd hv⟩
  norm_num [rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, trinomialSample, zpow_ofNat]

private theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.real PowerExtension.real trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.real
    (Or.inl zero_lt_one) (by simp [PowerExtension.real])

private theorem rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.complex PowerExtension.complex trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule013XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.complex
    (Or.inl Complex.one_mem_slitPlane) (by simp [PowerExtension.complex])

private theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample [CharZero 𝕜] (L : InterpretationLaws I P)
    (hd : P.powDefined 1 2⁻¹) (hv : P.pow 1 2⁻¹ = 1) :
    AllConditionsHold I P trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds I P trinomialSample (.int (.var "n")) ∧
      TermIsDefined I P trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body := by
  refine ⟨?_, trinomial_sample_outside_integer_guard, trinomial_sample_body L hd hv⟩
  norm_num [rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, trinomialSample, zpow_ofNat]

private theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.real PowerExtension.real trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.real
    (Or.inl zero_lt_one) (by simp [PowerExtension.real])

private theorem rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.complex PowerExtension.complex trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.complex
    (Or.inl Complex.one_mem_slitPlane) (by simp [PowerExtension.complex])

private theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample [CharZero 𝕜] (L : InterpretationLaws I P)
    (hd : P.powDefined 1 2⁻¹) (hv : P.pow 1 2⁻¹ = 1) :
    AllConditionsHold I P trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds I P trinomialSample (.int (.var "n")) ∧
      TermIsDefined I P trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body := by
  refine ⟨?_, trinomial_sample_outside_integer_guard, trinomial_sample_body L hd hv⟩
  norm_num [rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, trinomialSample, zpow_ofNat]

private theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.real PowerExtension.real trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.real
    (Or.inl zero_lt_one) (by simp [PowerExtension.real])

private theorem rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.conditions ∧
      ¬ ConditionHolds FieldInterpretation.complex PowerExtension.complex trinomialSample (.int (.var "n")) ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex trinomialSample rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent.body :=
  rubi01_02_04_02Rule018XPowerTimesPowerOfXPowerSumReductionArbitraryMiddleExponent_sample InterpretationLaws.complex
    (Or.inl Complex.one_mem_slitPlane) (by simp [PowerExtension.complex])

end

end OSR.Rubi
