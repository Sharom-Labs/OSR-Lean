module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Quadratic weights in quartic power recurrences -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the scalar divisors and the domain of the written powers are needed. -/
def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:30"
  conditions := [.int (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.heads : List HeadSemantics := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.conditions
        (undefinedAtZerosOf rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.excluded) rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.result
        rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, undefinedAtZerosOf, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H4, H7, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H9)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 2) = (x ^ k1) ^ 2
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 2 * (x ^ 2)⁻¹) (2
      * k1 - 2) (H9)
      (by push_cast; ring) (hz3)
  have hz4 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H9 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H9)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨H12, ⟨⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H7) (H10)⟩, mul_ne_zero (H7) (H10)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.heads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.heads, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.heads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.heads, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

/-- Only the scalar divisors and the domain of the written powers are needed. -/
def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  conditions := [.int (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)] }

def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.heads : List HeadSemantics := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.conditions
        (undefinedAtZerosOf rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.excluded) rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.result
        rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, List.cons_append, List.nil_append, undefinedAtZerosOf, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H3, H5, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H7)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c
      * x ^ 4)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 4) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨H10, ⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H5) (H8)⟩, mul_ne_zero (H5) (H8)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.heads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.heads, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.heads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors.heads, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end OSR.Rubi
