module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Extract half-integer powers without sign or order selectors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The half-order split takes powers of the same base in both occurrences of the root. -/
private theorem mul_half_order [CharZero 𝕜] (L : InterpretationLaws I P) {e x : 𝕜} (k : ℤ)
    (h : P.powDefined (e * x) ((k : 𝕜) + 1 / 2)) :
    P.powDefined (e * x) ((k : 𝕜) + 1 / 2) ∧
      P.pow (e * x) ((k : 𝕜) + 1 / 2) = I.root (e * x) 2 * (e ^ k * x ^ k) :=
  L.pow_eq_of_half_integer_exponent k h (by ring) (by rw [mul_zpow])

/-- On the source domain the half-order roots exist; no positive or negative order test is needed. -/
def rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting with
    id := "integration.rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:160"
    conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1))))),
      .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.int (2)) (.int (-1)))))] }

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.conditions rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.body rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.result rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, ⟨k2, hi2⟩⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hp1 := mul_half_order L k2 H8
  have hr2 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb2])
  have hz2 : e ^ (k2 + 1) = e ^ k2
      * e := zpow_eq_of_exponent_shift (n := k2) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k2 * e) (k2 + 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k2 * x) (k2 + 1) (hn1)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨hr1, hr2⟩, hn3⟩, ⟨hp4.1, hp5.1⟩, H10⟩, hp3.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k2 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors_holds_real :
    rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then (1/2) else if k = "n" then (-1/2) else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors_holds_complex :
    rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then (1/2) else if k = "n" then (-1/2) else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨0, by norm_num⟩

/-- On the source domain the half-order roots exist; no positive or negative order test is needed. -/
def rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting with
    id := "integration.rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:164"
    conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.int (2)) (.int (-1)))))] }

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.conditions rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.body rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.result rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hp1 := mul_half_order L k1 H7
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k1 * e) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k1 * x) (k1 + 1) (hn1)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero (hn3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H8⟩, hn4⟩, hp3.1, hn6⟩, hp2.1, ?_⟩
  have hx1 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize x ^ k1 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors_holds_real :
    rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then (1/2) else if k = "c" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors_holds_complex :
    rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then (1/2) else if k = "c" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors.body := by
  norm_num [rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewritingWithoutOrderSelectors, rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, ComplexFunctions.sqrt]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
