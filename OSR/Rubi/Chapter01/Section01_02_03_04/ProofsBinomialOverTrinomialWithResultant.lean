module
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules051To055OfXPowerAndBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules056To058OfXPowerAndBinomialPowerByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules055To064OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Binomial over trinomial with resultant -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H13)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H14 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + 1) (r := P.pow (d + e * x ^ k1) q * (d + e
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, hp1.1, H11⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨hp3.1, H8⟩,
      hp3.1, H8⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:53"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H13)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H14 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + 1) (r := P.pow (d + e * x ^ k1) q * (d + e
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, hp1.1, H11⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨hp3.1, H8⟩,
      hp3.1, H8⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
