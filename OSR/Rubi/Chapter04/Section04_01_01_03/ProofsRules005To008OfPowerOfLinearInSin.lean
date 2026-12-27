module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #5: rewriting as the same integral. -/
theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.body rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + -1 * 1) * I.cos (e + f * x) ≠ 0 := by
    rw [show a * f * (2 * m + -1 * 1) * I.cos (e + f * x) = a * I.cos (e + f * x) * f *
        (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : a ^ 2 * (2 * m + -1 * 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * m + -1 * 1) = (2 * m - 1) * a ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp2.1, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨H5, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * b ^ 2 * m) / (a *
      (2 * m - 1) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * a * m * I.sin
      (e + f * x) ^ 2 + a * m - a * I.sin (e + f * x) ^ 2 + 2 * b * m * I.sin
      (e + f * x) ^ 3 - b * I.sin (e + f * x) ^ 3))) / ((2 * m - 1) * a ^ 2 * I.cos
      (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * m - 1 = 2 * m + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.body rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => Ho1 ⟨0, by push_cast; linear_combination (1) * h⟩
  have hn2 : b * f * m * I.cos (e + f * x) ≠ 0 := by
    rw [show b * f * m * I.cos (e + f * x) = b * I.cos (e + f * x) * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : b * m ≠ 0 := by
    rw [show b * m = b * m by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (m + 1))) / (m * I.cos
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
    have hi : I.cos (e + f * x) * (I.cos (e + f * x))⁻¹ = 1 := mul_inv_cancel₀ (by
      first
        | exact L.fn.sec_ne _ (by tauto)
        | exact L.fn.tan_ne _ (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.cos (e + f * x))⁻¹ * I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * (I.cos
        (e + f * x))⁻¹ * L.fn.sq (e + f * x) + a ^ 2 * I.cos (e + f * x) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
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
          (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.cos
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
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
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
  field_simp <;> ring

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
