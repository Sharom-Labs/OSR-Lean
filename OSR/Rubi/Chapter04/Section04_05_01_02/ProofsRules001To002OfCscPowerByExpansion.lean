module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13757
  description := "RUBI 4.5.1.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#1"

/-- integration.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13563
  description := "RUBI 4.5.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.conditions rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, RealFunctions.csc] at h
    tauto
  have hs0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, RealFunctions.csc, hd, hD w hw]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, en1, RealFunctions.csc, hd, hD w hw]
  · filter_upwards with w
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkn, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (n + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, en1, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) *
          (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n := by
      simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, eval, FieldInterpretation.real, hkn, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hK : env "d" * (Real.sin (env "e" + env "f" * t))⁻¹ ≠ 0 :=
      mul_ne_zero hd (inv_ne_zero hs0)
    rw [zpow_add_one₀ hK]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n = P
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hK ⊢
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.conditions rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, hs]
      exact fun h' => (h (by omega)).1
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, hs]
      exact fun h' => (h h').1
  · filter_upwards with w
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" ^ 2 + env "b" ^ 2 * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result) =
        fun w => 2 * env "a" * env "b" * (env "d")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
            (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m := by
      simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hs0 := (hD t hF.self_of_nhds).1
    rw [e1]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #1: splitting into two integrals. -/
theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.conditions
      rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body
      rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 4.5.1.2 #2: splitting into two integrals. -/
theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.conditions
      rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body
      rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_complex : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_real : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_complex : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_real : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents
