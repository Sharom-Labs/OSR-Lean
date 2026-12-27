module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_07_06.Lemmas.PartsForIntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9523
  description := "RUBI 4.7.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.6 #6: lowering `m` by 1. -/
theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.body rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.result
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.7.6 #6 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.conditions rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.body
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.result rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hp : env "p" = 1 := by
    simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval] using hcs (.eq (.var "p") (.int 1))
      (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate])
  simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn, hp,
    Toolkit.toInt_sub_one hm] at hcs hF ⊢
  obtain ⟨hm0, hb, hn0⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have hcos := fc.sec_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, h3⟩, fun Φ hΦ => ⟨⟨⟨h1, h2, h3⟩, hb, hn0⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_fieldInterpretation_sec fc hcos).comp t (Section04_07_06.hasDerivAt_affine (env "a") (env "b") t)
  have hs : I.fn .sec (env "a" + env "b" * t) ≠ 0 := by
    rw [fc.sec_eq]; exact inv_ne_zero hcos
  rw [em]
  rw [en] at hn0 ⊢
  have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (m + -1) *
      I.fn .sec (env "a" + env "b" * t) ^ (n - 1 + 1)) t := by simpa using hΦ
  have key := Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (n := n - 1) (K := ((n : 𝕜)⁻¹ * (env "b")⁻¹))
    (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t) hS hm0 (.inl hs) rfl hΦ'
  simp only [sub_add_cancel, Function.comp_apply] at key
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rw [zpow_sub_one₀ hs]
    simp only [fc.tan_eq, fc.sec_eq]
    push_cast
    field_simp
    ring
  · ring

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.conditions rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.body rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.result rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.tan (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.tan (a + b * x)) p * (I.tan (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.sin (a + b * x)) n * (I.sin (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p * (I.sin (a + b * x) - 1) * (I.sin (a + b * x) + 1) * (I.cos (a + b * x) * I.tan (a + b * x) + I.sin (a + b * x)))) / (I.cos (a + b * x) * I.sin (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.tan_eq (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p)) / (I.cos (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : I.tan (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.tan (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_real : rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.HoldsForAllExponents .real := rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_complex : rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.conditions rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.body rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.result rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.fn .cot (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.fn .cot (a + b * x)) p * (I.fn .cot (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a + b * x)) n * (I.cos (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p * (I.cos (a + b * x) - 1) * (I.cos (a + b * x) + 1) * (I.cos (a + b * x) + I.fn .cot (a + b * x) * I.sin (a + b * x)))) / (I.sin (a + b * x) * I.cos (a + b * x) ^ 2 * I.fn .cot (a + b * x) ^ 2)) (L.fn.cot_eq (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p)) / (I.fn .cot (a + b * x) ^ 2 * I.sin (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : I.fn .cot (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .cot (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_real : rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.HoldsForAllExponents .real := rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_complex : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_real : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real_integer_exponents
