module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Paired binomial recurrences at the leading coefficient -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:29"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, H4, H5, H7, hp⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c
      * x) m * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (a1 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 2 * b1 * b2 * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * ((k1 : 𝕜) / 2) * (p + 1) = b1 * b2 * (k1 : 𝕜) * (p + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H7)) (hn1)) (hn2)
  refine ⟨⟨⟨hp6.1, H9, hp7.1⟩, H9, hp8.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp7.1⟩, H9, hp8.1⟩, hn3⟩, hp3.1,
      hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a1 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c
      * x) m) / x ^ k1) (pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (a1 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X5 * X6 * (k1 : 𝕜) * X1 * (p + 1)) * hq1

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:48"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "b2") (.int 0)] }

private theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, H1, H5, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c
      * x) m * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (a1 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨hp6.1, H11, H12⟩, H11, H14⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, hp7.1⟩, H11, hp8.1⟩,
      mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩, hp3.1, mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a1 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c
      * x) m) / x ^ k1) (pow_fraction_pow_denominator L H11 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (a1 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : m + 2 * ((k1 : 𝕜) / 2) * p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X5 * X6 * X1 * (2 * m + (k1 : 𝕜) * p - (k1 : 𝕜) + 2)) * hq1

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:49"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "b2") (.int 0)] }

theorem rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real

theorem rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

end OSR.Rubi
