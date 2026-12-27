module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Leading power subtraction with the written denominators -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence uses the displayed denominators, without the extra order selectors. -/
def rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators : CalculusRule :=
  { rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:77"
    conditions := [.int (.var "p"),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (0)),
      .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.conditions rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.body rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.result rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators, rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H4, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H6)
      (by ring) (rfl)
  have hz1 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hz2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (e * x) ^ (2 * k1) = (e ^ k1) ^ 2 * (x ^ k1) ^ 2 := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1) ^ 2
      * (x ^ k1) ^ 2)) 1 (2 * k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : e ^ (2 * k1 - 1) = (e ^ k1) ^ 2
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (e * x) ^ (2 * k1 - 1) = (e ^ k1) ^ 2 * e⁻¹ * ((x ^ k1) ^ 2 * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m
      * ((e ^ k1) ^ 2 * e⁻¹ * ((x ^ k1) ^ 2 * x⁻¹))) 1 (2 * k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e * x) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2 * (x ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show e * x = e * x by ring, mul_zpow, hz1, hz2])
  have hp9 := L.pow_eq_of_zpow_eq (v := e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (e ^ k1) ^ 2 * e⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (2 * k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show e * x = e * x by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H7, H8⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize (a + b * x ^ 2) ^ k1 = X3 at *
  generalize b ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + n + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators_holds_real :
    rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then 0 else if k = "n" then 0 else if k = "p" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.body := by
  norm_num [rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators, rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨-1, by norm_num⟩

theorem rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators_holds_complex :
    rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then 0 else if k = "n" then 0 else if k = "p" then -1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators.body := by
  norm_num [rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDenominators, rubi01_01_02_08Rule006XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨-1, by norm_num⟩

/-- The recurrence uses the displayed denominators, without the extra order selectors. -/
def rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators : CalculusRule :=
  { rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction with
    id := "integration.rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:81"
    conditions := [.int (.var "n"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))) (.int (0)),
      .ne (.var "d") (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.conditions rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.body rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.result rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators, rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, H1, H4, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hp4 := L.shift 1 (k1 - 1) H7 rfl
    (show m + (k1 : 𝕜) + -1 * 1 = _ by push_cast; ring) (r := P.pow x m * x ^ (k1 - 1)) (by simp)
  have hp5 := L.shift 1 (k1 - 2) H7 rfl
    (show m + (k1 : 𝕜) + -1 * 1 + -1 = _ by push_cast; ring) (r := P.pow x m * x ^ (k1 - 2)) (by simp)
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz3)
  simp only [zpow_one, hp2.2, hp3.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨H7, ⟨hp2.1, hp3.1, hp6.1⟩, hp3.1, hp7.1⟩, H9⟩, ⟨⟨⟨hp3.1, hp4.1⟩,
      mul_ne_zero (H6) (H1)⟩, H6⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  rw [hz3]
  generalize P.pow x m = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : m + (k1 : 𝕜) + -1 * 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators_holds_real :
    rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then 0 else if k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.body := by
  norm_num [rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators, rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators_holds_complex :
    rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then 0 else if k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators.body := by
  norm_num [rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReductionWithWrittenDenominators, rubi01_01_02_08Rule010XPowerTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
