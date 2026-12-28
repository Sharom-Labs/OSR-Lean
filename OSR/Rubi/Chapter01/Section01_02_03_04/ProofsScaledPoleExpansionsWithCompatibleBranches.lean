module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules056To058OfXPowerAndBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules069To071OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules045To054OfXPowerAndBinomialPowerOverBinomialOrTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Scaled pole expansions with a compatible power branch -/

noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion with
    id := "integration.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:45"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "f") (.int 0)),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.conditions OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.body OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.result OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale, OSR.Rubi.rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hscale, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H9).2
  have hsd := S.scale f x (2 * n) hscale H2 H12
  obtain ⟨hfd, hfx⟩ := L.alg.mul_base f x (2 * n) hscale hsd H12
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := f * x) (e := m + -1 * 2 * n)
    (r := P.pow (f * x) m * (P.pow f (2 * n) * P.pow x (2 * n))⁻¹)
    1 (-1) 0 H8 hsd rfl (by push_cast; ring)
    (by rw [hfx]; simp only [zpow_neg, zpow_ofNat, pow_one, pow_zero, mul_one])
  simp only [hp4.2, hsq, mul_inv_rev] at H10 H13 ⊢
  have hp5 := L.shift (v := d + e * P.pow x n) (e := q + -1 * 1) (r := P.pow (d + e * P.pow x n) q
      * (d + e * P.pow x n)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, H9⟩, H9, hp5.1⟩, ⟨⟨hp4.1, H9, hp5.1⟩, H9⟩, ⟨H9, H12⟩, H13⟩,
      ⟨⟨hfd, pow_ne_zero _ (H7)⟩, hfd, pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 := L.pow_ne hfd
  have hx2 := L.pow_ne H9
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow f (2 * n) = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_real : rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_complex : rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.complex .complex)

/-- At x = 1 the scale is positive and the monomial order is 1/4. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale, rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

def rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:53"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.int (.var "n")) (.gt (.var "f") (.int 0)),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.conditions rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.body rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.result rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hscale, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H10).2
  have hsd := S.scale f x n hscale H2 H10
  obtain ⟨hfd, hfx⟩ := L.alg.mul_base f x n hscale hsd H10
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := f * x) (e := m + -1 * n)
    (r := P.pow (f * x) m * (P.pow f n * P.pow x n)⁻¹)
    1 (-1) 0 H9 hsd rfl (by push_cast; ring)
    (by rw [hfx]; simp only [zpow_neg, zpow_ofNat, pow_one, pow_zero, mul_one])
  simp only [hp4.2, hsq, mul_inv_rev] at H11 H14 ⊢
  have hp5 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e
      * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, H10, H11⟩, ⟨⟨hp4.1, H10, hp5.1⟩, H10⟩, ⟨H10, H13⟩, H14⟩, ⟨⟨hfd, H8⟩,
      hfd, H8⟩, ?_⟩
  have hx1 := L.pow_ne hfd
  have hx2 := L.pow_ne H10
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow f n = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_real : rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_complex : rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.complex .complex)

/-- At x = 1 the scale is positive and the monomial order is 1/4. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionWithCompatibleScale, rubi01_02_03_04Rule057XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

def rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale : CalculusRule :=
  { rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "f") (.int 0)),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.conditions rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.body rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.result rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, hscale, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H10).2
  have hsd := S.scale f x (2 * n) hscale H1 H8
  obtain ⟨hfd, hfx⟩ := L.alg.mul_base f x (2 * n) hscale hsd H8
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := f * x) (e := m + -1 * 2 * n)
    (r := P.pow (f * x) m * (P.pow f (2 * n) * P.pow x (2 * n))⁻¹)
    1 (-1) 0 H7 hsd rfl (by push_cast; ring)
    (by rw [hfx]; simp only [zpow_neg, zpow_ofNat, pow_one, pow_zero, mul_one])
  simp only [hp4.2, hsq, mul_inv_rev] at H9 H11 ⊢
  have hp5 := L.shift (v := a + c * (P.pow x n) ^ 2) (e := p + 1) (r := P.pow (a + c
      * (P.pow x n) ^ 2) p * (a + c * (P.pow x n) ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, H10⟩, H8, H9⟩, ⟨hp4.1, H8, hp5.1⟩, H10, H11⟩, ⟨⟨hfd, H6⟩, hfd,
      H6⟩, ?_⟩
  have hx1 := L.pow_ne hfd
  have hx2 := L.pow_ne H10
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow f (2 * n) = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale_holds_real : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale_holds_complex : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale_holds_of_laws InterpretationLaws.complex .complex)

/-- At x = 1 the scale is positive and the monomial order is 1/4. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1/4 else if key = "n2" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale.body := by
  norm_num [rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithCompatibleScale, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
