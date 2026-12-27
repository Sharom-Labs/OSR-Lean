module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at h ⊢
  refine ⟨h, ?_⟩
  obtain ⟨n, hn, _⟩ := h.1
  obtain ⟨m, hm, _⟩ := h.2
  simp only [hn, hm]
  linear_combination -((env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n) *
    (env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m * circle

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #57: rewriting as another integral. -/
theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.body
      rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.conditions rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.body rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.result rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 1) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * (a + b * I.sin
      (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1 + -1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : 2 * p - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) = (-1 / 2) * a * d * f * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H3)) (hn2)
  have hn4 : 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) = (-1) * a * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  refine ⟨⟨⟨hp5.1, hp2.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) - a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 - 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2))) / (a * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (2 * p - 1) * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 - a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) - 2 * b * I.sin (e + f * x)))) /
      (a * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (2 * p - 1) * I.cos
      (e + f * x) ^ 2)) hs1 ?_
  have hn5 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hn6 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hn7 : (((-1) * 2 * p - 1) / 2) + 1 ≠ 0 := by
    rw [show (((-1) * 2 * p - 1) / 2) + 1 = (-1 / 2) * (2 * p - 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show 2 * p - 1 = -2 * ((((-1) * 2 * p - 1) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 1) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : (((-1) * 2 * p - 1) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_real : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_complex : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.conditions rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.body rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.result rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Hg1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 3) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1 * 1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin
      (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (-2) * h)
  have hn3 : d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * d * f * g * (p + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H3)) (H2)) (hn2)
  have hn4 : g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * (p + 1) * g ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, H9⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2)) / (2 * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (p + 1) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 + 3 * a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) + 2 * b * I.sin (e + f * x))) /
      (2 * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (p + 1) * (a + b * I.sin
      (e + f * x)))) hs1 ?_
  have hn5 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : 2 * (((-1) * 2 * p - 3) / 2) + 1 ≠ 0 := by
    rw [show 2 * (((-1) * 2 * p - 3) / 2) + 1 = (-2) * (p + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show p + 1 = (-1 / 2) * (2 * (((-1) * 2 * p - 3) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 3) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * (((-1) * 2 * p - 3) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_real : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_complex : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
