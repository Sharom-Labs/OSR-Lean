module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Reciprocal binomial rewrites independently of the other factor's order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Reversal of a binomial uses its integral order, not the order of the unchanged factor. -/
def rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:90"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .int (.var "q")] }

private theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.conditions rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.body rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.result rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder, rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m * P.pow x (-1
      * n) ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H14 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x (-1 * n) = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + b * X2⁻¹ + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder_holds_real : rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder_holds_complex : rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralBinomialOrder_holds_of_laws InterpretationLaws.complex

/-- Reversal of a binomial uses its integral order, not the order of the unchanged factor. -/
def rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:91"
    conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "mn")),
      .int (.var "q")] }

private theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.conditions rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.body rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.result rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder, rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := -2 * mn) (r := (P.pow x mn ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + mn * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x mn ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * mn) (r := (P.pow x mn)⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H13 ⊢
  have hn1 : P.pow x mn * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x mn) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x mn = (P.pow x mn * e + d) by ring, ])
  have hx1 : P.pow x mn ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x mn)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x mn)⁻¹ = ((P.pow x mn
        * e + d)) / (P.pow x mn) by (generalize P.pow x mn = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x mn ^ (-k1) = (P.pow x mn ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x mn)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1 * (P.pow x mn ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x mn)⁻¹ = (P.pow x mn * e + d)
          * P.pow x mn ^ (-1 : ℤ) by (generalize P.pow x mn = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x mn), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp5.1⟩, hp1.1, H13⟩, ?_⟩
  have hx2 : P.pow x mn ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x mn = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder_holds_real : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder_holds_complex : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewritingWithIntegralBinomialOrder_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
