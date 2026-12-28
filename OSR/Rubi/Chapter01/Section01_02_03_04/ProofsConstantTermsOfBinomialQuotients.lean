module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules045To054OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Constant terms of binomial quotients -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion with
    id := "integration.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:49"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "a") (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.result OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H4⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H9 H12 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨H7, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩, ⟨H4, hp3.1,
      mul_ne_zero (H4) ((zpow_ne_zero k1 H2))⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_real : OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_complex : OSR.Rubi.rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.conditions := by
  norm_num [rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "a") (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H3⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 H9 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨H5, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, hp2.1, H9⟩, ⟨H3, hp3.1,
      mul_ne_zero (H3) ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : OSR.Rubi.rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.conditions := by
  norm_num [rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
