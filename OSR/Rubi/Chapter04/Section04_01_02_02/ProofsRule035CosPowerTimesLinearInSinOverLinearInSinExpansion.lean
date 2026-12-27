module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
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

/-- integration.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12891
  description := "RUBI 4.1.2.2 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:35" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#35"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Real.cos (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkp] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkp]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w +
          (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body =
        (env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hY := (hD t hF.self_of_nhds).2
    generalize (env "g" * Real.cos (env "e" + env "f" * t)) ^ q = Q
    generalize hE : env "a" + env "b" * Real.sin (env "e" + env "f" * t) = D at hY ⊢
    have hs : Real.sin (env "e" + env "f" * t) = (D - env "a") / env "b" := by
      rw [← hE]; field_simp; ring
    rw [hs]
    field_simp
    ring

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Complex.cos (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkp] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkp]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w +
          (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body =
        (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hY := (hD t hF.self_of_nhds).2
    generalize (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q = Q
    generalize hE : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) = D at hY ⊢
    have hs : Complex.sin (env "e" + env "f" * t) = (D - env "a") / env "b" := by
      rw [← hE]; field_simp; ring
    rw [hs]
    field_simp
    ring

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
/-- 4.1.2.2 #35: splitting into two integrals. -/
theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion, rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion, rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion, rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion, rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
