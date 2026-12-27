module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules019To031OfLinearPowerByExpansion
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9527
  description := "RUBI 4.7.9 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:22" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#22"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body
    rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.sec] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, RealFunctions.sec, (hD w hw).1]
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, Toolkit.intValue_real_neg_one, RealFunctions.sec, (hD w hw).1] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.cos (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2
    have ek : ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cos (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.cos (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body
    rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ (m < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2.2
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc, (hD w hw).1] at h ⊢
      exact h
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body =
        (env "e" + env "f" * t) ^ m * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.sin (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2.1
    have ek : ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sin (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.sin (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.fn .csc (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc (c + d * x)) n * (I.fn .csc (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨H5, H6, H7⟩, ⟨H5, H6, hp3.1⟩, H8⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csc (c + d * x)) n * P.pow (e + f * x) m * b) / (a * (a + b * I.sin (c + d * x)))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansion, rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule022LinearPowerTimesSecPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents
