module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne_zero H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.conditions rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.body rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.result rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne_zero H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_real : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne_zero H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.conditions rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.body rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.result rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne_zero H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_real : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.body rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.result rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "c" = c, env "d" = d at *
  obtain ⟨H2, H6, H7, H8⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H6 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H11 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H7) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn5)) ((L.root_ne_zero H11 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination I.root (g * I.sin (e + f * x)) 2 * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn5)) (hn12)
  refine ⟨⟨⟨⟨H11, H10⟩, hn11⟩, H11, H10, hn13⟩, ⟨H8, mul_ne_zero (H8) (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (g * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.body rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.result rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.sin (e + f * x) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H7, hn1⟩, H7, hn4⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.Holds .real := by
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    simpa [Condition.Holds, Defined, eval] using g
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  let u (w : ℝ) := Real.sin (env "e" + env "f" * w)
  let q (w : ℝ) := env "a" + env "b"*u w
  let v (w : ℝ) := env "c" + env "d"*u w
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ q w ∧ u w ≠ 0 ∧ v w ≠ 0 := by
    normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2] at source
    exact source.1.and (source.2.1.and source.2.2)
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro j hj
    simp only [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [near] with w hw
      normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2]
    · exact ⟨hw.1,hw.2.1⟩
    · exact ⟨hw.1,hw.2.2⟩
  · have s1 := slopes _ (show rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals[0]! ∈ rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    have s2 := slopes _ (show rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals[1]! ∈ rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2] at s1 s2
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hc, i1, i2]
    · normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, i1, i2]
      have ht := near.self_of_nhds
      convert (s1.const_mul (env "c")⁻¹).add (s2.const_mul (-env "d"*(env "c")⁻¹)) using 1
      · funext y
        dsimp
        ring
      · change Real.sqrt (q t)*((v t)⁻¹*(u t)⁻¹) = _
        change _ = (env "c")⁻¹*(Real.sqrt (q t)*(u t)⁻¹) +
          (-env "d"*(env "c")⁻¹)*(Real.sqrt (q t)*(v t)⁻¹)
        field_simp [hc, ht.2.1, ht.2.2]
        dsimp [v]
        ring

end

end OSR.Rubi
