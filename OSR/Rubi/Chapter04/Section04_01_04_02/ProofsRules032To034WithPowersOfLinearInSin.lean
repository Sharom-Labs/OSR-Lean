module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨H8, H8, H9⟩, ⟨mul_ne_zero (H6) (H7), mul_ne_zero (H6) (H7)⟩, ?_⟩
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.conditions rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.body rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.result rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H10 hn5)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn6 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn7 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn8 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn6) (hn7)
  have hn9 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero c d e f x H5 hn8
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn10 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
      (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
        (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H10 hn5)) ((L.root_ne_zero H11 hn10))) (hn4)
  have hn12 : d * f * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * I.root (a + b * I.sin (e + f * x)) 2 = d * f * I.root (a + b * I.sin
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H9) (H5)) ((L.root_ne_zero H10 hn5))
  refine ⟨⟨⟨Or.inr hp1.1, H11⟩, hn11⟩, ⟨⟨⟨H11, H10, hn12⟩, mul_ne_zero (by norm_num) (H9)⟩,
      fun _ => hn10, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.root (c + d * I.sin (e + f * x)) 2 * (a * d - b * c))) /
      (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H11
  refine eq_of_eq_add_mul_sub ((C * (2 * a * c * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) ^ 2 - a * d + b * c * I.sin (e + f * x) ^ 2 + b * c + 2 * b * d * I.sin
      (e + f * x) ^ 3)) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hs1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn5)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn10)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.conditions rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.body rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.result rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H9 hn5)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn6 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn7 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn8 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn6) (hn7)
  have hn9 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero c d e f x H5 hn8
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn10 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
      (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
        (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H9 hn5)) ((L.root_ne_zero H10 hn10))) (hn4)
  have hn12 : d * f * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * I.root (a + b * I.sin (e + f * x)) 2 = d * f * I.root (a + b * I.sin
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) (H5)) ((L.root_ne_zero H9 hn5))
  refine ⟨⟨⟨Or.inr hp1.1, H10⟩, hn11⟩, ⟨⟨⟨H10, H9, hn12⟩, mul_ne_zero (by norm_num) (H8)⟩,
      fun _ => hn10, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.root (c + d * I.sin (e + f * x)) 2 * (a * d - b * c))) /
      (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((C * (2 * a * c * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) ^ 2 - a * d + b * c * I.sin (e + f * x) ^ 2 + b * c + 2 * b * d * I.sin
      (e + f * x) ^ 3)) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hs1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn10)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.conditions rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.body rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.result rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨H8, H8, H9⟩, ⟨mul_ne_zero (H6) (H7), mul_ne_zero (H6) (H7)⟩, ?_⟩
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn5)
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn7 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_real : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.HoldsForAllExponents .real := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_complex : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
