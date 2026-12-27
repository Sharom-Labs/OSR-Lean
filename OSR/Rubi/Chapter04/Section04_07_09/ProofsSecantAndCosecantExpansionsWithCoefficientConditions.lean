module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules031To032OfLinearPowerByExpansion
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Expand secant and cosecant powers with formula conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions : CalculusRule := { rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion with
  id := "integration.rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:17"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.conditions
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.body rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.result
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions, rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdftan := hb2.mono fun x h => fc.tan_of _ (fc.sec_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * sn1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_real : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_complex : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

def rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions : CalculusRule := { rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion with
  id := "integration.rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:18"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.conditions
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.body rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.result
      rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions, rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hb2.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.csc (c + d * t)) n *
    (I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * cs1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_real : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_complex : rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule018LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

def rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions : CalculusRule := { rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion with
  id := "integration.rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:19"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.conditions rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.body rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.result
      rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions, rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have h0 := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .sec (c + d * x) ^ 2 * (1 - I.sin (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.powDefined_sub_ofNat_iff, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.fn .sec (c + d * x) = σ at *
  generalize I.sin (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_real : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_complex : rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule019LinearPowerTimesSecPowerOverLinearInSinExpansionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions : CalculusRule := { rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion with
  id := "integration.rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:20"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.conditions rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.body rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.result
      rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions, rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have h0 := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .csc (c + d * x) ^ 2 * (1 - I.cos (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.powDefined_sub_ofNat_iff, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .csc (c + d * x)) n = q at *
  generalize I.fn .csc (c + d * x) = σ at *
  generalize I.cos (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_real : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_complex : rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule020LinearPowerTimesCscPowerOverLinearInCosExpansionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate with
  id := "integration.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:22"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.conditions rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.body rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.result
      rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions, rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_real : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_complex : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate with
  id := "integration.rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.conditions rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.body rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.result
      rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions, rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨hm, hp⟩, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.powDefined_sub_one_iff, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.sin (c + d * x)) p = v at *
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_real : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_complex : rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule032LinearPowerTimesSinPowerTimesSecPowerOverLinearInCosExpansionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
