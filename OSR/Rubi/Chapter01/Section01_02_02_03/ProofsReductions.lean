module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules077To087OfOneOverProductOfQuadraticBinomialAndSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.result rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 4) (e := p + -1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 4) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp2.1, ⟨⟨hF, mul_ne_zero (H1) (H2)⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + c * x ^ 4) p = X1 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * p + 1 = D2 at *
  generalize eD3 : 4 * p + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule029QuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  simp only [show (b ^ 2 + -1 * 4 * a * c : 𝕜) = b ^ 2 + -4 * a * c from by ring]
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  refine ⟨⟨⟨H4, H5⟩, H1, H4, H5⟩, ⟨⟨⟨H1, mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (b ^ 2 + -4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule039QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H3 H4
  have hn2 := L.ne_zero_of_root_ne_zero H1 H2
  have hn3 : c ≠ 0 := fun h => hn2 (by linear_combination -a * h)
  refine ⟨⟨⟨H3, H4⟩, H1, H3, H4⟩, ⟨⟨⟨H1, hn3⟩, hn3⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H1 H2
  refine ⟨⟨⟨H1, H2⟩, H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule041QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H1 H2
  refine ⟨⟨⟨H1, H2⟩, H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule042QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hn2 : 2 * a * e - b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e - b * d) * (((-1) * 2 * a * e - b * d) / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * a * e + b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e + b * d) * (((-1) * 2 * a * e + b * d) / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : b ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) ≠ 0 := by
    rw [show b ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) = ((-1) * (2 * a * e - b * d) * (2 * a * e + b * d)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ H3)
  have hn5 : a ≠ 0 := fun h => H2 (by
    rw [show a * e ^ 2 / d ^ 2 = a * (e ^ 2 / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn7 : a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := b) (c := a * e ^ 2 / d ^ 2) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn5 hn4 (by linear_combination (norm := (field_simp; ring)) (1 / d ^ 2) * h)
  have hn8 : a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 = ((a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn7) (pow_ne_zero _ H3)
  have hn10 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero ((L.root_ne_zero H4 hn8)) (H5)
  have hn11 : e ≠ 0 := fun h => H2 (by
    rw [show a * e ^ 2 / d ^ 2 = e * (a * e / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn12 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ hn11
  refine ⟨⟨⟨H4, (L.root_ne_zero H4 hn8)⟩, H4, hn10⟩, hn12, ?_⟩
  have hs1 := L.root_sq _ H4
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2))) hs1 ?_
  have hx1 : I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H4 hn8)
  generalize I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hn2 : a ≠ 0 := fun h => H1 (by simp [h])
  have hn3 : e ≠ 0 := fun h => H1 (by simp [h])
  have hn4 : 0 ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) = ((-4) * a ^ 2 * e ^ 2) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn2)) (pow_ne_zero _ hn3)) (pow_ne_zero _ H2)
  have hn6 : d ^ 2 + e ^ 2 * x ^ 4 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := 0) (c := a * e ^ 2 / d ^ 2) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn2 hn4 (by linear_combination (norm := (field_simp; ring)) (a / d ^ 2) * h)
  have hn7 : a + a * e ^ 2 / d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show a + a * e ^ 2 / d ^ 2 * x ^ 4 = (a * (d ^ 2 + e ^ 2 * x ^ 4)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn2) (hn6)) (pow_ne_zero _ H2)
  have hn9 : (d + e * x ^ 2) * I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero ((L.root_ne_zero H3 hn7)) (H4)
  have hn10 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ hn3
  refine ⟨⟨⟨H3, (L.root_ne_zero H3 hn7)⟩, H3, hn9⟩, hn10, ?_⟩
  have hs1 := L.root_sq _ H3
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2))) hs1 ?_
  have hx1 : I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H3 hn7)
  generalize I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H2, hn1⟩, H2, H3⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule077OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H2, hn1⟩, H2, H3⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule078OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.conditions rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.body rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.result rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H1)⟩, fun _ => hn1⟩, ?_⟩
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_real : rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule094QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.conditions rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.body rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.result rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : 2 * d * (q + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn3⟩, hn3⟩, fun _ => hn1⟩, ?_⟩
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_real : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.conditions rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.body rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.result rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => hn1⟩, ?_⟩
  have hn3 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + (-(c * x ^ 4) + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_real : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.conditions rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.body rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.result rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1)
      (r := P.pow (b * x ^ 2 + c * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1)
      (r := P.pow (b * x ^ 2 + c * x ^ 4) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hx : x ≠ 0 := fun h => L.pow.ne_zero _ _ hF (by rw [h]; ring)
  refine ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero H1 H2) hx⟩, ?_⟩
  have hD : 4 * p + 3 ≠ 0 := H2
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : 4 * p + 3 = D1 at *
  field_simp
  subst eD1
  linear_combination X1 * hq1

theorem rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm_holds_real : rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm_holds_complex : rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_02_03Rule002QuadraticBinomialTimesQuarticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule035QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.conditions rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.body rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.result rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => hn1⟩, ?_⟩
  have hn3 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + (-(c * x ^ 4) + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_real : rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule095QuadraticBinomialPowerOverSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
