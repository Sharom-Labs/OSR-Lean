module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedAngleExponential
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ImaginaryVariable
import OSR.Toolkit.LinearCombination

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem angle_part_nonzero (E : HeadInterpretation ℂ) {a b d k M j v : ℂ} (hj : j ^ 2 = -1) (hk : k ≠ 0) (hM : M ≠ 0) (h : b * d * k = j * M)
    (hv : v ≠ 0) :
    Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) =
        Complex.cos (d * (a + b * Complex.log v)) + j * Complex.sin (d * (a + b * Complex.log v)) ∧
      Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        Complex.cos (d * (a + b * Complex.log v)) - j * Complex.sin (d * (a + b * Complex.log v)) := by
  have L := EulerFormulaLaw.complexWithHeads E
  have h1 : M * k⁻¹ = -(j * (b * d)) := by
    field_simp
    linear_combination j * h + M * hj
  have h2 : b * d * k * M⁻¹ = j := by rw [h, mul_inv_cancel_right₀ hM]
  constructor
  · rw [Complex.cpow_def_of_ne_zero hv, ← Complex.exp_add]
    exact L.exp hj (by linear_combination a * d * h2 - Complex.log v * h1)
  · rw [Complex.cpow_def_of_ne_zero hv, ← Complex.exp_add]
    exact L.exp_neg hj (by linear_combination -a * d * h2 + Complex.log v * h1)

private theorem angle_parts_nonzero (E : HeadInterpretation ℂ) {a b d k M v : ℂ} (hk : k ≠ 0) (hM : M ≠ 0)
    (h : b ^ 2 * d ^ 2 * k ^ 2 + M ^ 2 = 0) (hv : v ≠ 0) :
    Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) +
        -1 * Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        2 * b * d * k * M⁻¹ * Complex.sin (d * (a + b * Complex.log v)) ∧
      Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) +
        Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        2 * Complex.cos (d * (a + b * Complex.log v)) := by
  have h2 : (b * d * k * M⁻¹) ^ 2 = -1 := by
    field_simp
    linear_combination h
  obtain ⟨h3, h4⟩ := angle_part_nonzero E (a := a) (b := b) (d := d) h2 hk hM (by field_simp) hv
  rw [mul_assoc (-1 : ℂ) (Complex.exp _), h3, h4]
  constructor <;> ring

/-- At integral exponential orders the two new powers use no logarithm cut. -/
def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders : CalculusRule :=
  { rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders"
    offCutComplex := []
    conditions := .int (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) ::
      rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions }

def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.heads : List HeadSemantics := []

private theorem log_angles_5_hold (E : HeadInterpretation ℂ) :
    let r := rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders, rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  obtain ⟨⟨_, j, hj⟩, ⟨k, rfl⟩, hq⟩ := hc
  have hx : (PowerExtension.complexWithHeads E).powDefined x (1 * (k : ℂ)⁻¹) := by
    rw [hj]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x j h1
  have hxn : (PowerExtension.complexWithHeads E).powDefined x (-1 * (k : ℂ)⁻¹) := by
    rw [neg_one_mul, ← one_mul ((k : ℂ)⁻¹), hj, ← Int.cast_neg]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x (-j) h1
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := angle_parts_nonzero E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (PowerExtension.complexWithHeads E).pow x (-1 * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k) * (PowerExtension.complexWithHeads E).pow x (1 * (k : ℂ)⁻¹) =
      2 * b * d * k * Complex.sin (d * (a + b * Complex.log x)) := by
    have h7 := hD.1
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk)
  have q1 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hb rfl rfl
  have q3 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hd rfl rfl
  have q4 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hk rfl rfl
  have q5 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hxn⟩, hk, hx⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders_holds_complex :
    rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.HoldsForAllExponentsWithHeads rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => log_angles_5_hold E⟩

/-- At integral exponential orders the two new powers use no logarithm cut. -/
def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders : CalculusRule :=
  { rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders"
    offCutComplex := []
    conditions := .int (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) ::
      rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions }

def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.heads : List HeadSemantics := []

private theorem log_angles_6_hold (E : HeadInterpretation ℂ) :
    let r := rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders, rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  obtain ⟨⟨_, j, hj⟩, ⟨k, rfl⟩, hq⟩ := hc
  have hx : (PowerExtension.complexWithHeads E).powDefined x (1 * (k : ℂ)⁻¹) := by
    rw [hj]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x j h1
  have hxn : (PowerExtension.complexWithHeads E).powDefined x (-1 * (k : ℂ)⁻¹) := by
    rw [neg_one_mul, ← one_mul ((k : ℂ)⁻¹), hj, ← Int.cast_neg]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x (-j) h1
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := angle_parts_nonzero E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (PowerExtension.complexWithHeads E).pow x (-1 * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k) * (PowerExtension.complexWithHeads E).pow x (1 * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    have h7 := hD.2
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hxn⟩, hk, hx⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders_holds_complex :
    rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.HoldsForAllExponentsWithHeads rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => log_angles_6_hold E⟩

/-- At integral exponential orders the two new powers use no logarithm cut. -/
def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders : CalculusRule :=
  { rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders"
    offCutComplex := []
    conditions := .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1)))) ::
      rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions }

def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.heads : List HeadSemantics := []

private theorem log_angles_17_hold (E : HeadInterpretation ℂ) :
    let r := rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders, rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  obtain ⟨⟨_, j, hj⟩, ⟨k, rfl⟩, hq, hm⟩ := hc
  have hx : (PowerExtension.complexWithHeads E).powDefined x ((m + 1) * (k : ℂ)⁻¹) := by
    rw [hj]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x j h1
  have hxn : (PowerExtension.complexWithHeads E).powDefined x (-1 * (m + 1) * (k : ℂ)⁻¹) := by
    rw [neg_one_mul, neg_mul, hj, ← Int.cast_neg]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x (-j) h1
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := angle_parts_nonzero E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (PowerExtension.complexWithHeads E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (PowerExtension.complexWithHeads E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      2 * b * d * k * (m + 1)⁻¹ * Complex.sin (d * (a + b * Complex.log x)) := by
    exact hD.1
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk) (inv_ne_zero hm)
  have q1 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hb rfl rfl
  have q3 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hd rfl rfl
  have q4 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hk rfl rfl
  have q7 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hm rfl rfl
  have q5 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q7.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hxn⟩, hm, hk, hx⟩, q5.1⟩, ⟨q7.1, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  have a5 := zpow_ne_zero k hm
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders_holds_complex :
    rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.HoldsForAllExponentsWithHeads rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAtIntegralLogOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => log_angles_17_hold E⟩

/-- At integral exponential orders the two new powers use no logarithm cut. -/
def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders : CalculusRule :=
  { rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders"
    offCutComplex := []
    conditions := .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1)))) ::
      rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions }

def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.heads : List HeadSemantics := []

private theorem log_angles_18_hold (E : HeadInterpretation ℂ) :
    let r := rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders, rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  obtain ⟨⟨_, j, hj⟩, ⟨k, rfl⟩, hq, hm⟩ := hc
  have hx : (PowerExtension.complexWithHeads E).powDefined x ((m + 1) * (k : ℂ)⁻¹) := by
    rw [hj]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x j h1
  have hxn : (PowerExtension.complexWithHeads E).powDefined x (-1 * (m + 1) * (k : ℂ)⁻¹) := by
    rw [neg_one_mul, neg_mul, hj, ← Int.cast_neg]
    exact (InterpretationLaws.complexWithHeads E).pow.int_defined x (-j) h1
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := angle_parts_nonzero E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (PowerExtension.complexWithHeads E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (PowerExtension.complexWithHeads E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    exact hD.2
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hxn⟩, hm, hk, hx⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders_holds_complex :
    rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.HoldsForAllExponentsWithHeads rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAtIntegralLogOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => log_angles_18_hold E⟩

end OSR.Rubi
