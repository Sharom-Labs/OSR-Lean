module
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules069To071OfXPowerAndBinomialByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions

@[expose] public section

/-! # Trinomial power over binomial with resultant -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H7⟩ := hc
  obtain ⟨⟨H8, ⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c * (x ^ k1) ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H11⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H13⟩,
      ⟨⟨hp3.1, H7⟩, hp3.1, H7⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:67"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H6⟩ := hc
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
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H12 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ k1 + c * (x ^ k1) ^ 2) p * (a + b * x ^ k1 + c * (x ^ k1) ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H10⟩, ⟨hp4.1, ⟨hp1.1, hp2.1⟩, hp5.1⟩, hp1.1, H12⟩,
      ⟨⟨hp3.1, H6⟩, hp3.1, H6⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + b * X2 + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule071XPowerTimesTrinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
