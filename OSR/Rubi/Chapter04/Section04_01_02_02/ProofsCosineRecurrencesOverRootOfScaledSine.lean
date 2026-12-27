module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Cosine recurrence over a square root of scaled sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction with
  id := "integration.rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.conditions rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.body rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions, rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨hq1, H5, H3, hn7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 1) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * (a + b * I.sin
      (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1 + -1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have H7 := (mul_ne_zero_iff.mp hn1).1
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have hn2 : 2 * p - 1 ≠ 0 := fun h => hn7 (by linear_combination (-1 / 2) * h)
  have hn3 : a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) = (-1 / 2) * a * d * f * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H3)) (hn2)
  have hn4 : 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) = (-1) * a * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  refine ⟨⟨⟨hp5.1, hp2.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) - a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 - 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2))) / (a * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (2 * p - 1) * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 - a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) - 2 * b * I.sin (e + f * x)))) /
      (a * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (2 * p - 1) * I.cos
      (e + f * x) ^ 2)) hs1 ?_
  have hn5 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hn6 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  rw [show 2 * p - 1 = -2 * ((((-1) * 2 * p - 1) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 1) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : (((-1) * 2 * p - 1) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction with
  id := "integration.rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.conditions rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.body rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions, rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨hq1, H3, hn7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 3) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1 * 1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin
      (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have H7 := (mul_ne_zero_iff.mp hn1).1
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have hn2 : p + 1 ≠ 0 := fun h => hn7 (by linear_combination -2 * h)
  have hn3 : d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * d * f * g * (p + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H3)) (H2)) (hn2)
  have hn4 : g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * (p + 1) * g ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, H9⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2)) / (2 * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (p + 1) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 + 3 * a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) + 2 * b * I.sin (e + f * x))) /
      (2 * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (p + 1) * (a + b * I.sin
      (e + f * x)))) hs1 ?_
  have hn5 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : 2 * (((-1) * 2 * p - 3) / 2) + 1 ≠ 0 := by
    rw [show 2 * (((-1) * 2 * p - 3) / 2) + 1 = (-2) * (p + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show p + 1 = (-1 / 2) * (2 * (((-1) * 2 * p - 3) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 3) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * (((-1) * 2 * p - 3) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
