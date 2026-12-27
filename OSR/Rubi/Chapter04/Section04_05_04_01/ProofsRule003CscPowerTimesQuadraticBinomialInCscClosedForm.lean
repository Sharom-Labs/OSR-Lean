module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1))))
  independent := ["b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13767
  description := "RUBI 4.5.4.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):3" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.conditions rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "C" * env "m") + (env "A" * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc1 := hc (.ne (.app2 .mul (.var "f") (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h hn1_0 hn1_1 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result) =
            fun w => (((env "A" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * env "m"))⁻¹) := by
      funext w
      simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body =
        ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (env "A")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * env "m"))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr0c : (env "C" * ((m : ℤ) : ℝ)) + (env "A" * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hr0
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"*env "f"*Pm*((m : ℤ) : ℝ) - env "A"*env "b"*env "f"*Pm) *
          hP + (-env "b"*env "f"*Pm) * hr0c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion
  _root_.OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #3: closed form. -/
theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.conditions
      rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.body
      rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_complex : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_complex : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_real : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm_holds_real_integer_exponents : rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm, rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "C") (.var "m")) (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedFormNondegenerate_holds_real_integer_exponents
