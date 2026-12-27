module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int (-1))) (.int 0)] }

private theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H2, hOrder⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) p) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹ + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2) 0 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : 2 * p - 1 ≠ 0 := fun h => hOrder (by linear_combination h)
  have hn3 : f * g * (2 * p + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
      (a + b * I.sin (e + f * x))) ≠ 0 := by
    rw [show f * g * (2 * p + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
        (a + b * I.sin (e + f * x))) = ((2 * p) - 1) * f * g * I.root (a + b * I.sin
        (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (H1)) (H7)) (hn1)
  have hn4 : 2 * p + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨H5, Or.inr hp2.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((3 * P.pow (g * I.cos (e + f * x)) p * b ^ 2) /
      (((2 * p) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (((-1) * 3 * P.pow (g * I.cos (e + f * x)) p) /
      (((2 * p) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) ^ 2)) hq1 ?_
  rw [show (2 * p) - 1 = 2 * p + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : 2 * p + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H2, hOrder⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have H3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by
      have hb2 : b ^ 2 = 0 := by simpa [ha, neg_eq_zero] using hq1
      by_contra hb; exact (pow_ne_zero _ hb) hb2
    exact hn1 (by simp [ha, hb])
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) p) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : 2 * p + 2 ≠ 0 := fun h => hOrder (by linear_combination (1 / 2) * h)
  have hn3 : a * f * g * (p + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show a * f * g * (p + 1) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * a * f * g * I.root (a + b * I.sin (e + f * x)) 2 * ((2 * p) + 2) by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2))
        (H1)) (H7)) (hn2)
  have hn4 : 2 * g ^ 2 * (p + 1) ≠ 0 := by
    rw [show 2 * g ^ 2 * (p + 1) = ((2 * p) + 2) * g ^ 2 by (field_simp)]
    exact mul_ne_zero (hn2) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, Or.inr hp4.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨⟨hp1.1, H6, hn3⟩, hn4⟩, fun _ => hn1⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (g * I.cos (e + f * x)) p * (a ^ 2 *
      (2 * p) + a ^ 2 + b ^ 2)) / (a * I.root (a + b * I.sin (e + f * x)) 2 * ((2 * p) + 2) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * (I.sin (e + f * x) ^ 2 *
      (2 * p) + I.sin (e + f * x) ^ 2 + 1))) / (a * I.root (a + b * I.sin (e + f * x)) 2 *
      ((2 * p) + 2) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hn5 : p + 1 ≠ 0 := by
    rw [show p + 1 = (1 / 2) * ((2 * p) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show (2 * p) + 2 = 2 * (p + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
