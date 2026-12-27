module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10006
  description := "RUBI 7.3.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#21"

/-- integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10107
  description := "RUBI 7.3.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : ¬ k < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hj0, hk0] at h
    tauto
  obtain ⟨hL0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, hkp, hj1, hk0, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hj1, hk0, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, he]
  · simp only [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, hkp, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "f" * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" * (env "e")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (env "d" + env "e" * t)⁻¹ := by
      simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have h1 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 1) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    rw [h1]
    generalize (env "f" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
    field_simp
    ring

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.conditions rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.body
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.result rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #21: splitting into two integrals. -/
theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
