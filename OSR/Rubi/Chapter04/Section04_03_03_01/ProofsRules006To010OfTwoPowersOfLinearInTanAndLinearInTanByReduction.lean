module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.var "b") (.var "c"))) (.int 0)]}

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, Ho2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * f * (b * c + a * d) * (n + 1) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (H4)) (H7)
  have hn3 : d * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * (b * c + a * d) * (n + 1) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H7)
  refine ⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, H12⟩, ⟨⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (-(A * a * c * d * m) - A * a * c * d * n - A * a * d ^
      2 * m * I.tan (e + f * x) + A * a * d ^ 2 * I.tan (e + f * x) - A * b * c * d * n * I.tan
      (e + f * x) - A * b * c * d * I.tan (e + f * x) + B * a * c ^ 2 * m - B * a * c ^ 2 + B * a *
      c * d * m * I.tan (e + f * x) - B * a * c * d * n * I.tan
      (e + f * x) - 2 * B * a * c * d * I.tan (e + f * x) - B * b * c * d * n * I.tan
      (e + f * x) ^ 2 - B * b * c * d * I.tan (e + f * x) ^ 2)) / (d * (n + 1) * (a + b * I.tan
      (e + f * x)) ^ 2 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : b * c + a * d ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩, H11⟩, ⟨⟨⟨⟨⟨H11, H8⟩, H11, H10⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (A * a * c * m + A * a * d * m * I.tan (e + f * x) - A * a * d * n * I.tan
      (e + f * x) - A * b * d * n * I.tan (e + f * x) ^ 2 + 2 * B * a * c * m * I.tan
      (e + f * x) + 2 * B * a * d * m * I.tan (e + f * x) ^ 2 - B * a * d * n * I.tan
      (e + f * x) ^ 2 + B * b * c * m * I.tan (e + f * x) ^ 2 + B * b * d * m * I.tan
      (e + f * x) ^ 3 - B * b * d * n * I.tan (e + f * x) ^ 3))) / (2 * m * a ^ 2 * (a + b * I.tan
      (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * m * (b * c + -1 * a * d) = (-2) * f * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn4 : 2 * a * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * a * m * (b * c + -1 * a * d) = (-2) * a * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H12, hp4.1⟩, H12, H11⟩, H12⟩, ⟨⟨⟨⟨⟨H12, H9⟩, H12, hp1.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (A * a * d * n * I.tan (e + f * x) ^ 2 + A * a * d * I.tan
      (e + f * x) ^ 2 + A * b * c * m * I.tan (e + f * x) ^ 2 + A * b * d * m * I.tan
      (e + f * x) ^ 3 + A * b * d * n * I.tan (e + f * x) ^ 3 + A * b * d * I.tan
      (e + f * x) ^ 3 + B * a * c * m + B * a * d * m * I.tan (e + f * x) - B * a * d * n * I.tan
      (e + f * x) - B * a * d * I.tan (e + f * x) - B * b * d * n * I.tan
      (e + f * x) ^ 2 - B * b * d * I.tan (e + f * x) ^ 2))) / (2 * a * m * (a + b * I.tan
      (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "m") (.var "n")) (.int 0)]}

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Hg1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H13, H10⟩, H13, hp3.1⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, H12⟩, mul_ne_zero (H4) (H8)⟩,
      mul_ne_zero (H2) (H8)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * B * m * I.tan (e + f * x))) / (a * (m + n) * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
