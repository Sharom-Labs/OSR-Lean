module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Moving a linear power into a quadratic power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI v4.16 #22: moving the power needs the balance and the written scales. -/
def rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales : CalculusRule := { rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:22"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.conditions rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.body rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.result rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales, rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * e + c * d * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = (d * (b * e - c * d + c * e
        * x)) / (e) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H2) (hn2)) (H3)
  have hz2 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * e + c * d
      * x) (e := (k1 : 𝕜)) (r := d ^ k1 * (b * e - c * d + c * e * x) ^ k1 * (e ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = d * (b * e - c * d + c * e * x)
          * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp4.1, hp5.1,
      mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 hn2))) (inv_ne_zero ((zpow_ne_zero k1 H3)))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_real : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_complex : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewritingWithWrittenScales_holds_of_laws InterpretationLaws.complex


/-- RUBI v4.16 #23: moving the power needs the balance and the written scales. -/
def rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales : CalculusRule := { rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:23"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.conditions rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.body rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.result rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales, rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq, rfl, hd, he⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow.ne_zero _ _ h2
  have e1 : (d + e * x) * (a * e + c * d * x) = d * e * (a + c
      * x ^ 2) := by linear_combination x * hq
  have h5 : a * e + c * d * x ≠ 0 :=
    right_ne_zero_of_mul (e1 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have hm : (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) := by push_cast; rfl
  have p1 := L.pow_eq_of_zpow_eq (-1) h3 hm rfl
  have p2 := L.pow_eq_of_zpow_eq (-1) h5 hm rfl
  have p3 := L.pow_eq_of_zpow_eq (-1) hd hm rfl
  have p4 := L.pow_eq_of_zpow_eq (-1) he hm rfl
  have p5 := L.shift (e := -1 + p) 1 (-1) h2 rfl (by push_cast; ring) rfl
  refine ⟨⟨p5.1, p2.1, L.pow_ne p2.1⟩, ⟨p3.1, p4.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, p4.2, p5.2, zpow_one]
  simp only [zpow_neg_one, inv_inv]
  generalize P.pow (a + c * x ^ 2) p = X at *
  generalize eA : d + e * x = A at *
  generalize eB : a + c * x ^ 2 = B at *
  field_simp
  linear_combination X * x * e1

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales_holds_real : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales_holds_complex : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewritingWithWrittenScales_holds_of_laws InterpretationLawsNearPoint.complex


end OSR.Rubi
