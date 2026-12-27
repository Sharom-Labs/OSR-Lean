module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.5 #39: rewriting as the same integral. -/
theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.body rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.result rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)) (hn2)
  have hn5 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn5
          (by linear_combination 1 * h)
  have hn7 : a + b * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn7)) ((L.root_ne_zero H8 hn3))) (H10)
  have hn9 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn7)) (H10)
  have hn10 : 2 * f * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show 2 * f * I.root (c + d * x ^ 2) 2 = 2 * f * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) ((L.root_ne_zero H8 hn3))
  have hn11 := L.ne_zero_of_root_ne_zero H9 H10
  have hn12 : e + f * x ^ 2 ≠ 0 := fun h => hn11 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨Or.inr hp1.1, H9⟩, hn4⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn8⟩, H8, ⟨H7, H9⟩, hn9⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩,
      H8, hn10⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩, ⟨fun _ => hn7, fun _ => hn12⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn7)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (e + f * x ^ 2) 2 = X3 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X3 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.body rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.result rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 (L.root_pow _ _ H9 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn6)) (H10)) (hn2)
  have hn8 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn9 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn8
          (by linear_combination 1 * h)
  have hn10 : c + d * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn6)) ((L.root_ne_zero H8 hn10))) (H10)
  have hn12 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn6)) ((L.root_ne_zero H8 hn10))
  refine ⟨⟨⟨H8, ⟨H7, Or.inr hp1.1⟩, hn7⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn11⟩, H9, ⟨H7, H8⟩, hn12⟩, ⟨⟨⟨⟨⟨⟨H7,
      H8⟩, H9, mul_ne_zero (by norm_num) (H10)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩, ⟨fun _ => hn6, fun _ => hn10⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn10)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X3 ^ 2) + d * x ^ 2 = D2 at *
  generalize eD3 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.conditions rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.body rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.result rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2] at H10 ⊢
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9)))
  have hn2 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9)))) ((L.pow.ne_zero _ _ H9))
  refine ⟨⟨⟨H8, ⟨H7, hr1⟩, hn1⟩, H8, ⟨H7, Or.inr hp1.1⟩, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hr3 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr3)
  have hx2 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx3 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx4 : e + f * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_real : rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_complex : rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
