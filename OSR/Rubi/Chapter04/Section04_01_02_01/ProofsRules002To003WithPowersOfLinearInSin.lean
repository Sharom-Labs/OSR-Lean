module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12873
  description := "RUBI 4.1.2.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:2" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.body
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.body →
      env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.result) = fun w => env "b" * w * (env "d")⁻¹ +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Real.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.body
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.body →
      env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate.result) = fun w => env "b" * w * (env "d")⁻¹ +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Complex.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.conditions
      rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.body rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.result
      rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, M, hM⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq_add_int (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * e2
    | grind

theorem rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule003TwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.conditions rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.body
        rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.result rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  refine ⟨hF, ⟨H4, H4⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_real : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_complex : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy, rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopy, rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule002LinearInSinOverLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents
