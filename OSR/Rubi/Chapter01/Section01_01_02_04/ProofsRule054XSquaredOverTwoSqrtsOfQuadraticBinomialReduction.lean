module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule054
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.conditions rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.body rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.result rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn3)) (hn2)
  have hn5 : b * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (c + d * x ^ 2) 2 = b * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H7 hn3))
  have hn6 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨H6, Or.inr hp1.1, hn4⟩, ⟨⟨⟨H6, H7, hn5⟩, H3⟩, fun _ => hn8, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients_holds_real : rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
