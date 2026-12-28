module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules025To036OfXPowerTimesQuadraticBinomialTimesQuarticPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quartic leading-term recurrences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the written leading-coefficient scales and only the power restrictions used to shift exponents. -/
def rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors : CalculusRule := { rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:21"
  conditions := [.int (.var "p"),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.conditions rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.body rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.result rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors, rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H2, H6, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have H3 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H9)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
          (inv_ne_zero (H3)))) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_real : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_complex : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep the written leading-coefficient scales and only the power restrictions used to shift exponents. -/
def rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors : CalculusRule := { rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:22"
  conditions := [.int (.var "p"),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.conditions rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.body rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.result rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors, rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H5, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H7)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H9⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H5) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H2)))
          (inv_ne_zero (H2)))) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors_holds_real : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors_holds_complex : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep the written leading-coefficient scales and only the power restrictions used to shift exponents. -/
def rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors : CalculusRule := { rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1))) (.int (0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))) (.int (0))] }

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.conditions rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.body rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.result rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors, rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H10, H2, H3⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have H4 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H11)
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2 + c
      * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p
      * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1
      * 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c
      * x ^ 4)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H11, hp4.1⟩, ⟨⟨⟨hp1.1, H12⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H10) (H4)) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H10) (H2)) (H3)⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * p + m + 1 = D2 at *
  generalize eD3 : m + 4 * p + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_real : rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_complex : rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenLeadingDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
