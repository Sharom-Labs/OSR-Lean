module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #68: splitting into two integrals. -/
theorem rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.conditions
      rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.body rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.result
      rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬a + -b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∧ ¬I.root
    (c + d * I.sin (e + f * x)) 2 = 0 ∨ P.powDefined (I.root (a + b * I.sin (e + f * x)) 2 * I.root
    (c + d * I.sin (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize I.root (a + b * I.sin (e + f * t)) 2 = z1 at *
  generalize I.root (c + d * I.sin (e + f * t)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : a + -b = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  grind

theorem rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule069OneOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtOfLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, H2, H3, Ho1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, -, -, -, -, -, -, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (c + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * ((k1 : 𝕜) / 2 + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * f * (a - b) * (a + b) * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : ((k1 : 𝕜) / 2 + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * (a - b) * (a + b) * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * b ^ 2 * (a * d * (k2 : 𝕜) + 2 * a * d + b * c *
      (k1 : 𝕜) + 2 * b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) + b * d * I.sin (e + f * x) *
      (k2 : 𝕜) + 4 * b * d * I.sin (e + f * x))) / (((k1 : 𝕜) + 2) * (a - b) * (a + b) *
      (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨hr1, hr1, H8⟩, ⟨H6, H6⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule072ThreeHalvesPowerOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H3, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn2 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn3 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined c d e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : (a + b * I.sin (e + f * x)) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show (a + b * I.sin (e + f * x)) * I.root (c + d * I.sin (e + f * x)) 2 = I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn5)) (H8)
  refine ⟨⟨⟨H7, (L.root_ne_zero H7 hn5)⟩, H7, hn7⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  obtain rfl : c = -(d * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule071SqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
