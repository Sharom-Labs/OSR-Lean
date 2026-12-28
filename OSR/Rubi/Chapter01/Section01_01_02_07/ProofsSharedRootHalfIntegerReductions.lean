module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Shared-root reductions with half-integer quadratic orders

The three-halves rule needs its literal constant power of `c`. In the
balanced rule a shift by an integer moves powers of the factored quadratic
between the two affine factors; the integer need not be negative.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The same reduction, with the domain conditions of the written expressions. -/
def rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower : CalculusRule := { rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction with
  id := rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.id ++ "WithDefinedConstantPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:22"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))),
    .ne (.var "d") (.int 0)] }

/-- No extra head meanings are needed. -/
def rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (two : ∀ p : 𝕜, P.powDefined 2 p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.conditions rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.body rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.result rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower, rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hq1, hp4, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have H1 := L.pow.ne_zero _ _ hp4
  have H4 : b ≠ 0 := fun hb => (L.pow.ne_zero _ _ H6) (by simp [hb])
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H6
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := two (n + -1 * 1)
  have hp5 := L.shift (v := c) (e := n + -1 * 1)
    (r := P.pow c (n + -1 * 2) * c) 1 1 hp4 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x) (e := n + -1 * 1)
    (r := P.pow (c + d * x) n * (c + d * x)⁻¹) 1 (-1) H5 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp5.2, hp6.2] at H7 ⊢
  have hn3 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn4 : c + -1 * d * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : b * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = b * I.root (-(b
        * c ^ 2) / d ^ 2 + b * x ^ 2) 2 by (field_simp)]
    exact mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨⟨hp3, hp5.1⟩, hp6.1⟩, hn4⟩, ⟨⟨⟨⟨hp3,
      hp4⟩, hr1, hn5⟩, H4⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X2 at *
  generalize P.pow 2 (n + -1 * 1) = X3 at *
  generalize P.pow c (n + -1 * 2) = X4 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_holds_real :
    rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.heads], fun E _ =>
    rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_holds_of_laws (InterpretationLaws.realWithHeads E) (fun _ => .inl (by norm_num))⟩

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_instance_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.body := by
  norm_num [rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower, rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_holds_complex :
    rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1) fun _ => by
        have harg : Complex.arg (2 : ℂ) = 0 := by
          simpa only [Complex.ofReal_ofNat] using Complex.arg_ofReal_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))
        exact .inl (mul_turn_mem_slitPlane (by norm_num) (by rw [harg]; linarith [Real.pi_gt_three])
          (by rw [harg]; linarith [Real.pi_gt_three]))

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 / 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower.body := by
  norm_num [rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReductionWithDefinedConstantPower, rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Complex.mem_slitPlane_iff]

/-- The same reduction, with the domain conditions of the written expressions. -/
def rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder : CalculusRule := { rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction with
  id := rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "WithIntegralAffineOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:23"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "n"),
    .eq (.app2 .add (.var "n") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

private theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.conditions rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.body rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.result rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder, rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, hq2, H1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨H6, H7⟩ := hF
  have H4 : b ≠ 0 := fun hb => (L.pow.ne_zero _ _ H7) (by simp [hb])
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H7 (by push_cast; ring)
  have hz1 : b ^ (-k1 - 2) = (b ^ k1)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k1 - 2) = ((-c + d * x) ^ k1)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k1 - 2) = ((c + d * x) ^ k1)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k1 + 4) = (d ^ k1) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k1) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k1 - 2) = (b ^ k1)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k1)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k1)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k1) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k1 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k1)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k1)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k1)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k1) ^ 2 * d ^ 4))) (-k1 - 2) H7
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (-k1 - 2) = ((-1 : 𝕜) ^ k1)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (-k1 - 2) = (c ^ k1)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := -1 * (k1 : 𝕜) + -1 * 2) (r := ((-1 : 𝕜) ^ k1)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ * ((c ^ k1)⁻¹ * (c ^ 2)⁻¹)) (-k1 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (2 * k1 + 3) = (d ^ k1) ^ 2
      * d ^ 3 := zpow_eq_of_exponent_shift (n := k1) H2 2 3 (by ring) (by simp only [zpow_ofNat])
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜) + 3) (r := (d ^ k1) ^ 2 * d ^ 3) (2
      * k1 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k1 + 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)) (k1 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k1 + 2) = b ^ k1
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 2) (r := b ^ k1 * b ^ 2) (k1 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (2 * k1 + 2) = (d ^ k1) ^ 2
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k1 : 𝕜) + 2) (r := (d ^ k1) ^ 2 * d ^ 2) (2
      * k1 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k1 - 1) = ((2 : 𝕜) ^ k1)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k1)⁻¹
      * (2 : 𝕜)⁻¹) (-k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (-k1 - 1) = ((-1 : 𝕜) ^ k1)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (-k1 - 1) = (c ^ k1)⁻¹
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((-1 : 𝕜) ^ k1)⁻¹
      * (-1 : 𝕜)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹)) (-k1 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k1 - 1) = ((-c + d * x) ^ k1)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k1)⁻¹ * (-c + d * x)⁻¹) (-k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  have hn5 : (2 : 𝕜) ^ k1 * (2 : 𝕜) * (b ^ k1 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k1 * (2 : 𝕜) * (b ^ k1 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k1 * b ^ k1
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1
        (by norm_num)))) ((zpow_ne_zero k1 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H6))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨⟨hp9.1, hp10.1⟩, hp11.1⟩,
      (L.pow.ne_zero _ _ H6)⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hr1⟩, ⟨hp5.1, hp6.1⟩, hn5⟩, hp7.1, hp8.1,
      mul_ne_zero ((zpow_ne_zero k1 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k1) ^ 2 * d ^ 4 * (2 * (-1 : 𝕜) ^ k1 * (2 : 𝕜) ^ k1 * c ^ k1
      * c - (-c + d * x) ^ k1 * c + (-c + d * x) ^ k1 * d * x))) / (2 * (-1 : 𝕜) ^ k1 * (-c + d
      * x) ^ k1 * (2 : 𝕜) ^ k1 * b ^ k1 * c ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx5 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx6 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx7 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx8 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx9 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (c + d * x) ^ k1 = X1 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize (-c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k1 = X6 at *
  generalize c ^ k1 = X7 at *
  generalize (2 : 𝕜) ^ k1 = X8 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_holds_real :
    rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_instance_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "p" then -(3 / 2) else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.body := by
  norm_num [rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder, rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact ⟨0, by simp⟩

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_holds_complex :
    rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "p" then -(3 / 2) else 1
    AllConditionsHold .complex .complex env rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder.body := by
  norm_num [rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReductionWithIntegralAffineOrder, rubi01_01_02_07Rule013LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Complex.mem_slitPlane_iff]
  exact ⟨0, by simp⟩

end OSR.Rubi
