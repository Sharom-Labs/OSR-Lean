module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Lowering the first of two quadratic powers at the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The reduction uses only the second leading coefficient and the two exponent sums. -/
def rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_04Rule018TwoQuadraticPowersReduction with
  id := "integration.rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:11"
  conditions := [.ne (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.conditions rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.body rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.result rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Rule018TwoQuadraticPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors, rubi01_02_01_04Rule018TwoQuadraticPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨H3, H4, H8⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f
      * x ^ 2) q * (d + e * x + f * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + b
      * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 2) (r := P.pow (a + b * x + c
      * x ^ 2) p * ((a + b * x + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H8))) (H3)) (H4)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H8))) (H3)) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : p + q = D2 at *
  generalize eD3 : 2 * p + 2 * q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule018TwoQuadraticPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The reduction uses only the second leading coefficient and the two exponent sums. -/
def rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:13"
  conditions := [.ne (.app2 .add (.var "p") (.var "q")) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
      env "q" = q at *
  obtain ⟨H2, H3, H6⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p
      * (a + c * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f
      * x ^ 2) q * (d + e * x + f * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + c * x ^ 2) p
      * ((a + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 2) (r := P.pow (a + c * x ^ 2) p
      * ((a + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))) (H2)) (H3)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : p + q = D2 at *
  generalize eD3 : 2 * p + 2 * q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
