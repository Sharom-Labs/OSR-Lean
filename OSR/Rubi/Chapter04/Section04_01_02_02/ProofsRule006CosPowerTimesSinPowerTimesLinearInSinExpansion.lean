module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12888
  description := "RUBI 4.1.2.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:6" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Real.cos (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, hkp, hkn]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, hkp, en1]
      exact ⟨h.1, fun h' => h.2 (by omega)⟩
  · filter_upwards with w
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkp, hkn]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkp, en1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body =
        (env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
            (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkp, hkn]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "d" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : k < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) k
      · lift k to ℕ using (by omega)
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "g" * Real.cos (env "e" + env "f" * t)) ^ q = P
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    field_simp

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Complex.cos (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, hkp, hkn]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, hkp, en1]
      exact ⟨h.1, fun h' => h.2 (by omega)⟩
  · filter_upwards with w
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkp, hkn]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkp, en1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body =
        (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
            (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkp, hkn]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "d" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : k < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) k
      · lift k to ℕ using (by omega)
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q = P
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #6: splitting into two integrals. -/
theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  clear trig
  field_simp
  subst hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents
