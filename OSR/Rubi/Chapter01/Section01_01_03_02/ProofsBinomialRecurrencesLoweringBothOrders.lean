module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Binomial recurrences lowering both orders -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:17"
    conditions := [.int (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, hm⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H4)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp6 := L.shift (v := c * x) (e := m + (k1 : 𝕜)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H4 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H6 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + -1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : c ^ k1 * (m + 1) ≠ 0 := by
    rw [show c ^ k1 * (m + 1) = c ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H1)) (hn1)
  refine ⟨⟨hp6.1, hp1.1, hp8.1⟩, ⟨⟨⟨hp2.1, hp1.1, H6⟩, hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "p"] [("c", [([], 1)])]
    (rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule019XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:28"
    conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H4, hn, hp⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (c * x) m * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H7 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := hp
  have hn2 : b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + 1) = b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) hn) (hn1)
  refine ⟨⟨hp7.1, hp1.1, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : (k1 : 𝕜) ≠ 0 := hn
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "p"] [("c", [([], 1)])]
    (rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule027XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

end OSR.Rubi
