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

/-- integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10105
  description := "RUBI 7.3.4 #21"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#21"

/-- integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10202
  description := "RUBI 7.3.7 #21"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#21"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t hF
  have hb : env "b" = env "c" ^ 2 := by
    have h := hc (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW : env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hcz, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj1 : j ≠ -1 := by
    intro h; apply hm1; rw [hm, h]; norm_num
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body →
      0 < env "a" + env "c" ^ 2 * w ^ 2 ∧
        (-1 < env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ ∧
          env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ < 1) ∧
        (j < 0 →
          Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb] at h
    have hs : Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2) ≠ 0 := by tauto
    refine ⟨Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)), ?_, ?_⟩ <;>
      tauto
  obtain ⟨hQ, ⟨h1, h2⟩, hA0⟩ := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hQw, ⟨hw1, hw2⟩, hAw⟩ := hD w hw
    have hj : j + 1 < 0 → j < 0 := by omega
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hm1, hQw.le,
      (Real.sqrt_pos.mpr hQw).ne', hw1, hw2]
    exact fun h => hAw (hj h)
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result) =
        fun w =>
          Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) ^ (j + 1) *
            (env "c" * (env "m" + 1))⁻¹ := by
      funext w
      simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body =
        Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ^ j *
          (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹ := by
      simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    rw [hfun, hEF]
    have hA := Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic hQ h1 h2
    have hor : Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ≠ 0 ∨
        0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hA0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t hA
    refine (hP.mul_const _).congr_deriv ?_
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    generalize Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ^ j = R
    field_simp

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.conditions rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.body
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.result
  exact rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #21: closed form. -/
theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.arctanh
    (c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)) (m + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.arctanh
    (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) (((hasDerivAt_id' t).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)))).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = P.pow
    (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m *
    (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hp1
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents
