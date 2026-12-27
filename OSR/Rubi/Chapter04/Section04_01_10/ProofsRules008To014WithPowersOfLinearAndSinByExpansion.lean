module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_real_integer_exponents : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.Holds .real := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[0]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    have d2 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[1]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Real.cos_two_mul] at d2
      have eq := Real.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_complex_integer_exponents : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.Holds .complex := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, FieldInterpretation.complex] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[0]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    have d2 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[1]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,Defined,eval,FieldInterpretation.complex]
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,eval,FieldInterpretation.complex,assignmentWithIntegralValues] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Complex.cos_two_mul] at d2
      have eq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule008SinOverLinearExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule008SinOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule008SinOverLinearExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13021
  description := "RUBI 4.1.10 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#8"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.conditions rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body → env "c" +
      env "d" * w ≠ 0 := by
    intro w h
    simpa [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd] using hD w hw
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (Real.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result) =
        fun w => Real.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I1" w +
            Real.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring_nf
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body =
        Real.sin (env "e" + env "f" * t) * (env "c" + env "d" * t)⁻¹ := by
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [show Real.sin (env "e" + env "f" * t) =
        Real.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
        Real.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) +
        Real.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
            Real.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) by
      rw [← Real.sin_add]; congr 1; field_simp; ring]
    ring

theorem rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.conditions rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simpa [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd] using hD w hw
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Complex.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (Complex.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result) =
        fun w => Complex.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I1" w +
            Complex.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring_nf
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body =
        Complex.sin (env "e" + env "f" * t) * (env "c" + env "d" * t)⁻¹ := by
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [show Complex.sin (env "e" + env "f" * t) =
        Complex.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
        Complex.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) +
        Complex.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
            Complex.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) by
      rw [← Complex.sin_add]; congr 1; field_simp; ring]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.10 #14: splitting into two integrals. -/
theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.conditions
      rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.body rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.result
      rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals := by
  intro env _ t hF
  simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 h1 h2
  have hx1 := fc.double (2 * e + f * t) (e + f * t * 2⁻¹) (by field_simp)
  have hsc0 := fc.sq (e + f * t * 2⁻¹)
  generalize I.sin (e + f * t * 2⁻¹) = sn1 at *
  generalize I.cos (e + f * t * 2⁻¹) = cs1 at *
  have hsc2 := fc.sq (2 * e + f * t)
  generalize I.sin (2 * e + f * t) = sn2 at *
  generalize I.cos (2 * e + f * t) = cs2 at *
  generalize P.pow (c + d * t) m = W1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_real : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.HoldsForAllExponents .real :=
  rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_complex : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule008SinOverLinearExpansion_holds_complex_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule008SinOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule008SinOverLinearExpansion, rubi04_01_10Rule008SinOverLinearExpansionNondegenerate]) (by simp)
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule008SinOverLinearExpansion_holds_real_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule008SinOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule008SinOverLinearExpansion, rubi04_01_10Rule008SinOverLinearExpansionNondegenerate]) (by simp)
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_real_integer_exponents
