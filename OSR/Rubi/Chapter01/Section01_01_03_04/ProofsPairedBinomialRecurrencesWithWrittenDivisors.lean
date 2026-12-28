module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule011XPowerTimesBinomialPowerTimesBinomialReduction
import OSR.Toolkit.ProportionalFactors

@[expose] public section

/-! # Paired binomial recurrences with written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction with
    id := "integration.rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:18"
    conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.body rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨Ho1, H4, hm⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H2 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H11
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n
      * P.pow x n)) 1 1 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H2)) (hn1)
  have hn3 : a * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * P.pow e n * (m + 1) = P.pow e n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.pow_ne hsc1.1)) (H4)) (hn1)
  refine ⟨⟨hp4.1, H11, H12⟩, ⟨⟨⟨hp1.1, H11, hp5.1⟩, hn2⟩, hsc1.1, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.conditions := by
  norm_num [rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := "integration.rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:19"
    conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, Ho1, ha, hb, hm⟩ := hc
  obtain ⟨⟨⟨H12, H13, H14⟩, H15, H16⟩, H17⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H12)
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H1 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n * P.pow x (n
      * 2⁻¹) ^ 2)) 1 1 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2, hp1.2]; simp only [zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a1 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (a1 + b1 * P.pow x (n * 2⁻¹)) p * (a1 + b1 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a1 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a1 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : a1 * a2 * e * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) H1) hm
  have hn3 : a1 * a2 * P.pow e n * (m + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (L.pow_ne hsc1.1)) hm
  refine ⟨⟨⟨hp5.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨hp2.1, H13, hp6.1⟩, H13, hp7.1⟩, hn2⟩, hsc1.1, hn3⟩,
      ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a1 + b1 * X1) p = X4 at *
  generalize P.pow (a2 + b2 * X1) p = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X4 * X5 * c * X1 * (2 * m + p * n + n + 2)) * hq1

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 2 else if key = "b2" then -1 else if key = "a1" ∨ key = "a2" then 2 else if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions := by
  norm_num [rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction with
    id := "integration.rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:24"
    conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1))) (.int (0))] }

private theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.conditions rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.body rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.result rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors, rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, H6, H2⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have H3 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 + 1) = e ^ k1 * e * (x ^ k1 * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1) (r := P.pow (e * x) m * (e ^ k1 * e
      * (x ^ k1 * x))) 1 (k1 + 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1) (r := e ^ k1 * e) (k1 + 1) (H3)
      (by push_cast; ring) (hz1)
  have hb2 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp4 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H10, hp1.1, H12⟩, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp3.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (H3))) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * (p + 2) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.conditions := by
  norm_num [rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReductionWithWrittenDivisors, rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(-1 : ℤ), by norm_num⟩

/-- The balanced recurrence retains its exponent relation, scale branch, and divisors. -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

section
variable [CharZero 𝕜]

private theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ e x m n : 𝕜, I.lt 0 e → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.conditions
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hor, ha, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) :=
    hor.elim (fun ⟨k, hk⟩ => Toolkit.scaled_pow_add_eq_mul K he0 ((I.toInt?_eq _ _).1 hk) h₁ h₂)
      fun h => scale e x m n h h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hen, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
      (c * (a * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * (P.pow e n)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [hXn1, K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * c * y) * hrel

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors_holds_real : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_03_04.real_scaled_pow_add

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_03_04.complex_scaled_pow_add

end

/-- Proportional binomials still have a defined source at x = 1. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions := by
  norm_num [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerateWithWrittenDivisors, rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
