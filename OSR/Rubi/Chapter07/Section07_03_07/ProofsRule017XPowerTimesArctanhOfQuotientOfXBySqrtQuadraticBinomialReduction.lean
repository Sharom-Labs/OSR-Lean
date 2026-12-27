module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions -- shake: keep (Lean needs it here; no declaration says why)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03_07.Lemmas.ArtanhOverSqrtQuadratic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10104
  description := "RUBI 7.3.4 #17"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#17"

/-- integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10201
  description := "RUBI 7.3.7 #17"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" = env "c" ^ 2 := by
    have h := hc (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj1 : j ≠ -1 := by
    intro h; apply hm1; rw [hm, h]; norm_num
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ 0 < env "a" + env "c" ^ 2 * w ^ 2 ∧
        (-1 < env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ ∧
          env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb] at h
    have hs : Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2) ≠ 0 := by tauto
    refine ⟨?_, Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)), ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
  obtain ⟨hd0, hQ, h1, h2⟩ := hD t hF.self_of_nhds
  have hj1' : j + 1 < 0 → j < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, hQw, -⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hQw.le, (Real.sqrt_pos.mpr hQw).ne']
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hdw, hQw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hd, hm1,
      hQw.le, (Real.sqrt_pos.mpr hQw).ne', hw1, hw2]
    tauto
  · simp only [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) *
            (env "d" * (env "m" + 1))⁻¹ +
          -env "c" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body =
        (env "d" * t) ^ j *
          Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) := by
      simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    rw [hfun, hEF]
    have hA := Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic hQ h1 h2
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    generalize Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) = A
    generalize (env "d" * t) ^ j = R
    generalize (env "d" * t) ^ (j + 1) = R1
    field_simp
    ring

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.conditions rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.body
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.result rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.integrals
  exact rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #17: raising `m` by 1. -/
theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne_zero_of_root_ne_zero hbb.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => c * v *
    (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_mul ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbdi hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents
