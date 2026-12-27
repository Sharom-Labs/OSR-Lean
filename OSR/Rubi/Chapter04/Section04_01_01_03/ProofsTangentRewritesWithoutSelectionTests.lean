module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Tangent rewrites by integral shifts and the squared-cosine identity -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use only the algebraic conditions of the written tangent rewrite. -/
def rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:4"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.conditions rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.body rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.result rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests, rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k2, hi1⟩⟩ := hc
  obtain rfl : p = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have H3 : a ≠ 0 := by
    intro h
    have hb : b = 0 := by
      rw [h, zero_pow two_ne_zero, zero_add, neg_one_mul, neg_eq_zero, pow_eq_zero_iff two_ne_zero] at hq1
      exact hq1
    apply hw0
    rw [h, hb, zero_mul, add_zero]
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * (1 / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp), h, zero_mul])
  have hz1 : I.sin (e + f * x) ^ (2 * k2) = (I.sin (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k2) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-(2 * k2)) = ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k2) (L.fn.tan_ne _ H6) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := 2 * (k2 : 𝕜)) (r :=
      (I.sin (e + f * x) ^ k2) ^ 2 * ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹) (2 * k2)
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp), mul_zpow, ← zpow_mul (I.cos (e + f * x)),
            show (-1 : ℤ) * (2 * k2) = -(2 * k2) by ring, hz1, hz2])
  have hz3 : a ^ (2 * k2) = (a ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k2 : 𝕜)) (r := (a ^ k2) ^ 2) (2 * k2) (H3)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k2) ^ 2) (2 * k2) (hn1)
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_exponent_split (k := k2)
    (e := m + -1 * (2 * (k2 : 𝕜)) * 2⁻¹) (by field_simp) H8
  have hp5val : P.pow (a + b * I.sin (e + f * x)) (m + -1 * (2 * (k2 : 𝕜)) * 2⁻¹) =
      P.pow (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hw0)).2
    exact hp5.2.symm
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz5 : I.cos (e + f * x) ^ (2 * k2) = (I.cos (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.fn.tan_ne _ H6) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a + b * I.sin (e + f * x)) ^ (-k2) = ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      2 * (k2 : 𝕜) * 2⁻¹) (r := (a ^ k2) ^ 2 * (I.cos (e + f * x) ^ k2) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H3)) (pow_ne_zero _
      ((L.fn.tan_ne _ H6)))) (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k2 = 2 * k2 by ring, show (-1 : ℤ) * k2 = -k2 by ring, hz3, hz5, hz6])
  simp only [hp1.2, hp3.2, hp4.2, hp5val, hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k2 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k2 (L.fn.tan_ne _ H6))))) (inv_ne_zero ((zpow_ne_zero k2
      (L.pow.ne_zero _ _ H8))))⟩, hp3.1, ?_⟩
  have hx3 : (a + b * I.sin (e + f * x)) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H8))
  have hx4 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx5 : I.cos (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X1 ^ k2 = X4 at *
  generalize P.pow (a + b * X2) m = X5 at *
  generalize a ^ k2 = X6 at *
  generalize (a + b * X2) ^ k2 = X7 at *
  field_simp

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_real : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_complex : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

/-- Use only the algebraic conditions of the written tangent rewrite. -/
def rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:6"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (.var "m")] }

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.conditions rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.body rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.result rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests, rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a * (I.cos (e + f * x))⁻¹ + -1 * b * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹) = a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have hi : I.cos (e + f * x) * (I.cos (e + f * x))⁻¹ = 1 :=
      mul_inv_cancel₀ (L.fn.tan_ne _ (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.cos (e + f * x))⁻¹ * I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * (I.cos
        (e + f * x))⁻¹ * L.fn.sq (e + f * x) + a ^ 2 * I.cos (e + f * x) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have H4 : a ≠ 0 := by
    intro h
    have hb : b = 0 := by
      rw [h, zero_pow two_ne_zero, zero_add, neg_one_mul, neg_eq_zero, pow_eq_zero_iff two_ne_zero] at hq1
      exact hq1
    apply hw0
    rw [h, hb, zero_mul, add_zero]
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz1)
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hp3 := L.pow_eq_of_zpow_eq (v := (I.cos (e + f * x))⁻¹) (e := -1 * (k1 : 𝕜)) (r := I.cos
      (e + f * x) ^ k1) (-k1) (inv_ne_zero ((L.fn.tan_ne _ H6)))
      (by push_cast; ring) (by
      rw [show (I.cos (e + f * x))⁻¹ = I.cos (e + f * x) ^ (-1 : ℤ) by
          (generalize I.cos (e + f * x) = X1 at *; field_simp), ← zpow_mul (I.cos
            (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring])
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz2 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : a ^ (-(2 * k1)) = ((a ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹) (e := -1 *
      (k1 : 𝕜)) (r := (I.cos (e + f * x) ^ k1)⁻¹ * ((a ^ k1) ^ 2)⁻¹ * (a + b * I.sin
      (e + f * x)) ^ k1) (-k1) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H4)) ((L.fn.tan_ne _ H6)))
      (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ = I.cos (e + f * x) * a ^
          (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (a + b * I.sin (e + f * x)), show (2 : ℤ) * (-k1) = -(2 * k1) by
            ring, show (-1 : ℤ) * (-k1) = k1 by ring, hz2, hz3])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H6, H7⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H6)), hp3.1⟩, ⟨(L.fn.sec_of _
      (L.fn.tan_ne _ H6)), H6⟩, hp4.1⟩, hp2.1, ?_⟩
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * (X2 * X1⁻¹)) p = X3 at *
  generalize (a + b * X2) ^ k1 = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_real : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_complex : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

/-- Use only the algebraic conditions of the written tangent rewrite. -/
def rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:26"
    conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.conditions rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.body rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.result
      rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests, rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨k, hk⟩ := hc
  obtain rfl : p = 2 * k := by linear_combination 2 * hk
  obtain ⟨⟨ht, hp⟩, hm⟩ := hF
  have h0 := L.pow.ne_zero _ _ hp
  have hc0 := L.fn.tan_ne _ ht
  rw [L.fn.tan_eq] at h0
  have hs0 : I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul h0
  have h1 : 1 - I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  have h2 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  simp only [h1, h2, L.powDefined_two_mul_int_iff_ne_zero, L.pow_int_defined_iff_ne_zero, L.pow_two_mul_int, L.pow_int, L.fn.tan_eq,
    mul_zpow, inv_zpow] at hm ⊢
  refine ⟨⟨⟨hs0, hm⟩, pow_ne_zero 2 hc0, zpow_ne_zero _ (pow_ne_zero 2 hc0)⟩, ?_⟩
  rw [pow_two (I.cos _), mul_zpow]
  ring

theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_real : rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_complex : rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
