module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Exact linear–quadratic order shifts

For the shared-root rewrite, the integer shift comes from the order of the
linear factor. For the derivative subtraction, the only extra power is the
written constant power `c^(n-1)`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed formula with only its domain conditions. -/
def rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift : CalculusRule := { rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "WithIntegralShift"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:14"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

private theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.conditions rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.body rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.result rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift, rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have H7 : b ≠ 0 := fun hb => (L.pow.ne_zero _ _ H10) (by simp [hb])
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (b ^ k1
      * (-c + d * x) ^ k1 * (c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ ≠ 0 := by
    rw [show -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ = (b * (-c + d
        * x)) / (d ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H7) (hn2)) (pow_ne_zero _ H4)
  have hp3 := L.pow_eq_of_zpow_eq (v := -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x
      * d⁻¹) (e := (k1 : 𝕜)) (r := b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(b * c ^ 2) / d ^ 2 * c⁻¹ + b * x * d⁻¹ = b * (-c + d * x)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show b ^ k1 * (-c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ = ((-c + d * x) ^ k1
        * b ^ k1) / ((d ^ k1) ^ 2) by (generalize d ^ k1 = X5 at *; generalize (-c + d * x) ^ k1 = X4 at *; generalize b ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k1 hn2)) ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp2.1, ⟨⟨H3, H4⟩, hp3.1⟩, hn4⟩, ?_⟩
  have hx2 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize (-c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  field_simp

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_holds_real :
    rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.HoldsForAllExponents .real := 
  rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_instance_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.body := by
  norm_num [rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift, rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  exact ⟨0, by simp⟩

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_holds_complex :
    rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift.body := by
  norm_num [rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralShift, rubi01_01_02_07Rule014LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  exact ⟨0, by simp⟩

/-- The printed formula with only its domain conditions. -/
def rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower : CalculusRule := { rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction with
  id := rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "WithDefinedConstantPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:34"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "p") (.int (-1)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))] }

/-- No extra head meanings are needed. -/
def rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.conditions rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.body rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.result rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower, rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H4, hp, hC⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1)
    (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 H6 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1)
    (r := P.pow (a + b * x ^ 2) p) 1 0 H6 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨H5, hC⟩, H6⟩, ⟨⟨hC, hp4.1⟩, hn2⟩, ?_⟩
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow c (n + -1 * 1) = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_holds_real :
    rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.heads], fun E _ =>
    rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_instance_real :
    let env : String → ℝ := fun k => if k = "n" ∨ k = "p" ∨ k = "x" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.body := by
  norm_num [rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower, rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_holds_complex :
    rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower_instance_complex :
    let env : String → ℂ := fun k => if k = "n" ∨ k = "p" ∨ k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower.body := by
  norm_num [rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReductionWithDefinedConstantPower, rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Complex.mem_slitPlane_iff]

end OSR.Rubi
