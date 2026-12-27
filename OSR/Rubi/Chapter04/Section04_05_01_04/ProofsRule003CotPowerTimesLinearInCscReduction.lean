module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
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

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13503
  description := "RUBI 4.5.1.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "m" + (-1) ≠ 0 := by
    have h := hc1
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Real.cot_eq_cos_div_sin] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 →
          (env "e" *
          (Real.cos ((env "c" + (env "d" * w))) / Real.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Real.cot_eq_cos_div_sin] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2, Real.cot_eq_cos_div_sin] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        Real.cot_eq_cos_div_sin] at h hn1_0 hn1_1 hn1_2 ⊢
    try tauto
  · simp only [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 2) *
        ((env "a" * env "m") +
        ((env "b" * (env "m" + (-1))) * (Real.sin ((env "c" + (env "d" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, RealFunctions.csc, Real.cot_eq_cos_div_sin, sub_eq_add_neg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.result) =
            fun w => (((((-1) * env "e") *
            ((env "e" *
            (Real.cos ((env "c" + (env "d" * w))) / Real.sin ((env "c" + (env "d" * w)))))) ^ (m -
            1)) * ((env "a" * env "m") +
            ((env "b" * (env "m" + (-1))) * (Real.sin ((env "c" + (env "d" * w))))⁻¹))) *
            (((env "d" * env "m") * (env "m" + (-1))))⁻¹) +
            (((-1) * (env "e") ^ 2) * (env "m")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.body =
        ((env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m) *
        (env "a" + (env "b" * (Real.sin ((env "c" + (env "d" * t))))⁻¹)) := by
      simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, RealFunctions.csc, Real.cot_eq_cos_div_sin]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" +
        (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) * env "e"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "e")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))) hs0)))).mul ((hasDerivAt_const t ((env "a" * env "m"))).add ((hasDerivAt_const t ((env "b" * (env "m" + (-1))))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t ((((env "d" * env "m") * (env "m" + (-1))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    have hn1_2c : ((m : ℤ) : ℝ) + (-1) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" +
        (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          1) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m) =
          ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m +
          1) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m +
          2) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) = Pm
      generalize Real.sin (env "c" + env "d" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #3: lowering `m` by 2. -/
theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.conditions
      rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.body
      rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb3.self_of_nhds
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.fn UnaryOperation.cot (c + d * v)) hb2m.self_of_nhds
    (hco.const_mul _)).const_mul _).mul (((hcs').const_mul _).const_add _)).mul_const _).neg).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy_holds_complex : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy, rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy_holds_real : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy, rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy, rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents
