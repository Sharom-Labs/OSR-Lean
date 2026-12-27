module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Recurrences for affine sine powers without order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "c"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int 0)] }

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H5, H6, H4, hq0, hqS⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.sin
      (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨hp3.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (H5) (H4)) (H8)⟩, mul_ne_zero (H5) (H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * (a * d - b * c) *
      (a * d * n - a * d - b * c + b * d * n * I.sin (e + f * x) - 2 * b * d * I.sin
      (e + f * x))) / (a * (a + b * I.sin (e + f * x)) ^ 2 * (c + d * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * n - b * c) + (b * d * (n - 1)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (P.pow (c + d * I.sin (e + f * x)) n / (a * b * (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) hweighted ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "c"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (.int 0)] }

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H4, H1, hq0, hqS⟩ := hc
  have H5 : a ≠ 0 := by
    intro ha
    subst a
    have hb : b ≠ 0 := by
      intro hb
      exact H1 (by simp [hb])
    simp [hb] at hq0
    exact H1 (by simp [hq0])
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨H7, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H4)) (H1)) (H8)⟩, mul_ne_zero
      (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * b ^ 2 *
      (a * d * n + a * d - b * c + b * d * n * I.sin (e + f * x))) / (a * (a + b * I.sin
      (e + f * x)) ^ 2 * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * (n + 1) - b * c) + (b * d * n) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (-P.pow (c + d * I.sin (e + f * x)) n / (a * (a + b * I.sin (e + f * x)) ^ 2 * (a * d - b * c))) hweighted ?_
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "c"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int 0)] }

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H6, H7, H4, hq0, hqS⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp2.1, ⟨⟨H8, mul_ne_zero (mul_ne_zero (H6) (H4)) (H9)⟩, mul_ne_zero (H6) (H7)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * b *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (a *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * n - b * c) + (b * d * (n - 1)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (P.pow (c + d * I.sin (e + f * x)) n / (a * b * (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) hweighted ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
