module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, Ho1, Ho2, Ho3, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (c + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + -1 * b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * f *
        (a - b) * (a + b) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (hn3)
  have hn5 : ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + -1 * b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * (a - b) *
        (a + b) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨hp1.1, hp5.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a * d - b * c) * (a * d * (k2 : 𝕜) - 2 * a * d + b * c *
      (k1 : 𝕜) + 2 * b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) + b * d * I.sin (e + f * x) *
      (k2 : 𝕜))) / (((k1 : 𝕜) + 2) * (a - b) * (a + b) * (c + d * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.conditions rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.body rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.result rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : 0 ^ 2 - d ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H5)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero 0 d e f x H4 hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination d * h)
  have hn3 : d * I.sin (e + f * x) ≠ 0 := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H5) (hn2)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (d * I.sin
      (e + f * x)) 2 * (d * I.sin (e + f * x))) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H8 ⊢
  have hn4 : I.root (a + b * I.sin (e + f * x)) 2 * (I.root (d * I.sin (e + f * x)) 2 * (d * I.sin
      (e + f * x))) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (I.root (d * I.sin (e + f * x)) 2 * (d * I.sin
        (e + f * x))) = d * I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (hn2)) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H6)))) ((L.root_ne_zero H7 hn3))
  have hn5 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn6 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn7 : f * (a ^ 2 + -1 * b ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * (a ^ 2 + -1 * b ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
        (e + f * x)) 2 = f * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
        (e + f * x)) 2 * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H6)))) ((L.root_ne_zero H7 hn3))) (hn5)) (hn6)
  refine ⟨⟨⟨hr1, Or.inr hp2.1⟩, hn4⟩, ⟨⟨⟨⟨hr1, H7⟩, hn7⟩, H1⟩, fun _ => (L.pow.ne_zero _ _ H6),
      fun _ => hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(b * (a + 2 * b * I.sin (e + f * x)))) / (I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin (e + f * x)) 2 * (a - b) * (a + b) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx3 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : a - b ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction_holds_real : rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction_holds_complex : rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule068OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
