module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12743
  description := "RUBI 4.1.3.1 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):37" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#37"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.result rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧ env "c" + env "d" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Real.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "B" * (env "d")⁻¹ * Φ "I1" w +
            -((env "B" * env "c" - env "A" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t)) *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hC0⟩ := hD t hF.self_of_nhds
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = G0
    generalize hE : env "c" + env "d" * Real.sin (env "e" + env "f" * t) = Dz at hC0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.result rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧ env "c" + env "d" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "B" * (env "d")⁻¹ * Φ "I1" w +
            -((env "B" * env "c" - env "A" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "A" + env "B" * Complex.sin (env "e" + env "f" * t)) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hC0⟩ := hD t hF.self_of_nhds
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = G0
    generalize hE : env "c" + env "d" * Complex.sin (env "e" + env "f" * t) = Dz at hC0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.3.1 #37: splitting into two integrals. -/
theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.conditions
      rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.body
      rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.result rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hb10 hb20
  grind

theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.body rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.result rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, hq1, H4, H5, H6, H7, H8⟩ := hc
  have hv1 : 2 * n + 3 ≠ 0 := fun h => (by norm_num : (8 : 𝕜) ≠ 0) (by
      linear_combination 4 * hq1 - (2 * n - 3) * h)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp2.1, H9, (L.root_ne_zero H9 hn5)⟩, ⟨⟨⟨⟨H9, H10⟩, mul_ne_zero (H5) (hv1)⟩, hv1⟩,
      fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * B * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * a * d * n + b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin
      (e + f * x)))) / ((2 * n + 3) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n *
      (2 * A * a * c * n + 3 * A * a * c + 2 * A * a * d * n * I.sin
      (e + f * x) + 3 * A * a * d * I.sin (e + f * x) + 2 * A * b * c * n * I.sin
      (e + f * x) + 3 * A * b * c * I.sin (e + f * x) + 2 * A * b * d * n * I.sin
      (e + f * x) ^ 2 + 3 * A * b * d * I.sin (e + f * x) ^ 2 + 2 * B * a * c * n * I.sin
      (e + f * x) + B * a * c * I.sin (e + f * x) + 2 * B * a * d * n + B * a * d * I.sin
      (e + f * x) ^ 2 + 2 * B * b * c * n * I.sin (e + f * x) ^ 2 + B * b * c + 2 * B * b * d * n *
      I.sin (e + f * x) + B * b * d * I.sin (e + f * x)))) / (I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * n + 3) * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) hs1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * n + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule038SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy, rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy, rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy_holds_real : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy, rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy, rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents
