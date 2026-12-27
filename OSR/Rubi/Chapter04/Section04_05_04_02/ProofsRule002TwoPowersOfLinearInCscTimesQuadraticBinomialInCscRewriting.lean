module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_05_01_01Rule002CscPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))))]
  conditions := [.gt (.var "n") (.int (1)), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["b", "c", "d", "n"]
  priority := 4345
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_03_01_01Rule002TanPowerReductionCopy : CalculusRule where
  id := "integration.release4173_4_3_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.int (2)))))]
  conditions := [.gt (.int (-1)) (.var "n")]
  independent := ["b", "c", "d", "n"]
  priority := 4045
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13578
  description := "RUBI 4.5.4.2 #2"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):2" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          (k < 0 → env "c" + env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) *
        (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
        (env "a" - env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, RealFunctions.csc, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
            (env "A" + env "C" * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = P
    generalize (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k = Q
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #2: raising `m` by 1. -/
theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.conditions
      rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.body
      rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_off_all_cuts : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_complex : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_off_all_cuts

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_complex : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting, rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real_integer_exponents
