module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules068To093
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Expanding the quartic half-power over a quadratic binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the domain of the written scale and the square root is required. -/
def rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:75"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.body rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H2, ⟨k1, hi1⟩, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H10, H11⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 = (a + b * x ^ 2 + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (a + b
      * x ^ 2 + c * x ^ 4) ^ k1) k1 H10
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hz1 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2)) (k1 + 1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H9 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c
      * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩,
      H11⟩, ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H9)
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real := rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written scale and the square root is required. -/
def rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:76"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.body rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H8 (by push_cast; ring)
  have hb1 : (a + c * x ^ 4) ^ k1 = (a + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * (a + c * x ^ 4) ^ k1) k1 H8
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hz1 : (a * e ^ 2 + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c * d ^ 2)) (k1 + 1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : (a + c * x ^ 4) ^ (k1 + 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1 * (a + c * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))) (H9)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩, H9⟩,
      ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩,
      hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real := rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
