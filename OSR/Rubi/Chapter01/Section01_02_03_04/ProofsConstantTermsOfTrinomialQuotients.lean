module
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules065To066OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules067To068OfXPowerAndBinomialByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Constant terms of trinomial quotients -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:62"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "d") (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hb1 : (f * x) ^ (2 * k1) = (f ^ k1) ^ 2 * (x ^ k1) ^ 2 := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz1]
  have hp4 := L.shift (v := f * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1) ^ 2
      * (x ^ k1) ^ 2)) 1 (2 * k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H9 H11 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + -1 * 1) (r := P.pow (a + c
      * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨H7, hp2.1⟩, hp1.1, hp5.1⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H11⟩, ⟨pow_ne_zero _ (H6),
      hp3.1, mul_ne_zero (pow_ne_zero _ (H6)) (pow_ne_zero _ ((zpow_ne_zero k1 H1)))⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : a + c * (x ^ k1) ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : a + c * X2 ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:63"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H5, H6⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H12 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + -1
      * 1) (r := P.pow (a + b * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c
      * (x ^ k1) ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨H7, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp5.1⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H12⟩,
      ⟨mul_ne_zero (H6) (H5), hp3.1, mul_ne_zero (mul_ne_zero (H6) (H5)) ((zpow_ne_zero k1 H2))⟩,
      ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : a + b * x ^ k1 + c * (x ^ k1) ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : a + b * X2 + c * X2 ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
