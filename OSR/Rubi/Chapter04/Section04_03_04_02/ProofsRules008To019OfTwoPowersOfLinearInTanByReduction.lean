module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs of the reduction rules (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.body rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, hq1, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H15, hp4.1⟩, H15, H13⟩, H15⟩, ⟨⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (H4)) (H5)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H2)) (H5)) (H1)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (A * a * d * n * I.tan (e + f * x) ^ 2 + A * a * d * I.tan
      (e + f * x) ^ 2 + A * b * c * m * I.tan (e + f * x) ^ 2 + A * b * d * m * I.tan
      (e + f * x) ^ 3 + A * b * d * n * I.tan (e + f * x) ^ 3 + A * b * d * I.tan
      (e + f * x) ^ 3 + B * a * c * m + B * a * d * m * I.tan (e + f * x) - B * a * d * n * I.tan
      (e + f * x) - B * a * d * I.tan (e + f * x) - B * b * d * n * I.tan
      (e + f * x) ^ 2 - B * b * d * I.tan (e + f * x) ^ 2 + 2 * C * a * c * m * I.tan
      (e + f * x) + 2 * C * a * d * m * I.tan (e + f * x) ^ 2 - C * a * d * n * I.tan
      (e + f * x) ^ 2 - C * a * d * I.tan (e + f * x) ^ 2 + C * b * c * m * I.tan
      (e + f * x) ^ 2 + C * b * d * m * I.tan (e + f * x) ^ 3 - C * b * d * n * I.tan
      (e + f * x) ^ 3 - C * b * d * I.tan (e + f * x) ^ 3))) / (2 * a * m * (a + b * I.tan
      (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, hq1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H13, hp4.1⟩, H13, H12⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (H4)) (H5)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H2)) (H5)) (H1)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (A * a * d * n * I.tan (e + f * x) + A * a * d * I.tan
      (e + f * x) + A * b * c * m * I.tan (e + f * x) + A * b * d * m * I.tan
      (e + f * x) ^ 2 + A * b * d * n * I.tan (e + f * x) ^ 2 + A * b * d * I.tan
      (e + f * x) ^ 2 + 2 * C * a * c * m + 2 * C * a * d * m * I.tan
      (e + f * x) - C * a * d * n * I.tan (e + f * x) - C * a * d * I.tan
      (e + f * x) + C * b * c * m * I.tan (e + f * x) + C * b * d * m * I.tan
      (e + f * x) ^ 2 - C * b * d * n * I.tan (e + f * x) ^ 2 - C * b * d * I.tan
      (e + f * x) ^ 2))) / (2 * a * m * (a + b * I.tan (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.body rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, hq1, -, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show d * f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * d * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (H2)
  have hn3 : a * d * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show a * d * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * a * d * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H7)) (H2)
  refine ⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, H15⟩, ⟨⟨⟨⟨⟨H15, H11⟩, H15, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)) *
      (A * d ^ 2 - B * c * d + C * c ^ 2))) / (a * d * (n + 1) * (a + b * I.tan (e + f * x)) *
      (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, hq1, -, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show d * f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * d * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (H2)
  have hn3 : a * d * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show a * d * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * a * d * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H7)) (H2)
  refine ⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)) *
      (A * d ^ 2 + C * c ^ 2))) / (a * d * (n + 1) * (a + b * I.tan (e + f * x)) *
      (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.body rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, hq1, -, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H16, H12⟩, H16, H14⟩, H16⟩, ⟨⟨⟨⟨⟨H16, H12⟩, H16, hp1.1⟩, mul_ne_zero (mul_ne_zero (H7)
      (H5)) (H2)⟩, mul_ne_zero (mul_ne_zero (H4) (H7)) (H2)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * C * m * (c + d * I.tan (e + f * x))) / (b * d * (m + n + 1) * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, hq1, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H14, H11⟩, H14, H13⟩, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, hp1.1⟩, mul_ne_zero (mul_ne_zero (H7)
      (H5)) (H2)⟩, mul_ne_zero (mul_ne_zero (H4) (H7)) (H2)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * C * m * (c + d * I.tan (e + f * x))) / (b * d * (m + n + 1) * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate : CalculusRule := {rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction with
  id := rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))
      (.int 0)]}

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
        rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate, rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H16, hp4.1⟩, H16, H14⟩, H16, H16⟩, ⟨⟨⟨⟨⟨H16, H12⟩, H16, hp1.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H10)⟩, mul_ne_zero (H6) (H10)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H16 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real : rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex : rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_04_02Rule016TwoPowersOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate : CalculusRule := {rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))
      (.int 0)]}

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.conditions rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body
        rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H14, hp4.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, hp1.1⟩, mul_ne_zero
      (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6) (H9)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_real : rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_complex : rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_04_02Rule017TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.body rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H3, Ho1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * f *
        (a * d - b * c) * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * (a * d - b * c) *
        (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H15, hp1.1⟩, H15, H13⟩, H15, H15⟩, ⟨⟨⟨⟨⟨H15, hp1.1⟩, H15, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H15 rfl⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_real : rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .real := rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule018TwoPowersOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Ho1, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * f *
        (a * d - b * c) * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * (a * d - b * c) *
        (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H13, hp1.1⟩, H13, H12⟩, H13, H13⟩, ⟨⟨⟨⟨⟨H13, hp1.1⟩, H13, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_real : rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .real := rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_04_02Rule019TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
