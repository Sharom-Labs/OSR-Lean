module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Matched double-angle phases at any weight order

Use `c = 2*a` and `d = 2*b` directly. This admits matched stationary phases
and does not divide by the frequency. In the expansions the source power is
an unchanged weight; in the reciprocal rewrites it shifts by an integer.
Neither argument needs to inspect the order of the source power.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the two equations matching the double-angle phase are needed. -/
def rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles : CalculusRule := { rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion with
  id := "integration.rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m:4"
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b"))] }

private theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.conditions rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.body rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.result
      rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles, rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-2 * u) * h4

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_real : rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .real :=
  rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_complex : rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule004CosSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.complex

/-- Only the two equations matching the double-angle phase are needed. -/
def rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles : CalculusRule := { rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion with
  id := "integration.rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m:5"
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b"))] }

private theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.conditions rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.body rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.result
      rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles, rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  ring

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_real : rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .real :=
  rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_complex : rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule005SinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.complex

/-- Only the two equations matching the double-angle phase are needed. -/
def rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles : CalculusRule := { rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion with
  id := "integration.rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m:32"
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b"))] }

private theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.conditions rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.body rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.result
      rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles, rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-4 * s ^ 2 * u) * h4

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_real : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .real :=
  rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_complex : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansionAtMatchedDoubleAngles_holds_of_laws InterpretationLaws.complex

/-- Only the two equations matching the double-angle phase are needed. -/
def rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles : CalculusRule := { rubi04_07_04Rule026SinPowerOverCosRewriting with
  id := "integration.rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:26"
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b"))] }

private theorem rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.conditions
      rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.body rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.result
      rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles, rubi04_07_04Rule026SinPowerOverCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [he1, he2]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles_holds_real : rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.HoldsForAllExponents .real :=
  rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles_holds_complex : rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule026SinPowerOverCosRewritingAtMatchedDoubleAngles_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Only the two equations matching the double-angle phase are needed. -/
def rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles : CalculusRule := { rubi04_07_04Rule027SinPowerOverSinRewriting with
  id := "integration.rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:27"
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b"))] }

private theorem rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.conditions
      rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.body rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.result
      rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles, rubi04_07_04Rule027SinPowerOverSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [he1, he2]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles_holds_real : rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.HoldsForAllExponents .real :=
  rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles_holds_complex : rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule027SinPowerOverSinRewritingAtMatchedDoubleAngles_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
