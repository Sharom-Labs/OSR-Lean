module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:103"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9622
  description := "RUBI 5.3.4 #103"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:103" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#103"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body
    rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.result rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate])
  have hn1_1 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "q" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "q") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "q" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "q" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "q" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    have hq : 1 + env "c" ^ 2 * w ^ 2 ≠ 0 := by positivity
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1_1 hn1_2 ⊢
    tauto
  · simp only [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * (t) ^ 2))) ^ (m + 1) *
        ((1 + ((env "c") ^ 2 * (t) ^ 2)))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * (w) ^ 2))) ^ (m + 1) *
            (env "a" + (env "b" * Real.arctan ((env "c" * w))))) *
            (((2 * env "e") * (env "q" + 1)))⁻¹) +
            ((((-1) * env "b") * env "c") * (((2 * env "e") * (env "q" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body =
        (t * ((env "d" + (env "e" * (t) ^ 2))) ^ (m)) *
        (env "a" + (env "b" * Real.arctan ((env "c" * t)))) := by
      simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul ((hasDerivAt_id' t).pow 2)))).mul ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_arctan _).comp t ((hasDerivAt_const t (env "c")).mul (hasDerivAt_id' t)))))).mul (hasDerivAt_const t ((((2 * env "e") * (env "q" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hq0 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by positivity
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.arctan (env "c" * t) = Z
      field_simp
      ring
    · have hdm : (env "d" + (env "e" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "d" + (env "e" * (t) ^ 2))) ^ m =
          ((env "d" + (env "e" * (t) ^ 2))) ^ (m - 1) * ((env "d" + (env "e" * (t) ^ 2))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * (t) ^ 2))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "d" + (env "e" * (t) ^ 2))) ^ (m + 1) =
          ((env "d" + (env "e" * (t) ^ 2))) ^ (m - 1) * ((env "d" + (env "e" * (t) ^ 2))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * (t) ^ 2))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "d" + (env "e" * (t) ^ 2))) ^ (m + 2) =
          ((env "d" + (env "e" * (t) ^ 2))) ^ (m - 1) * ((env "d" + (env "e" * (t) ^ 2))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * (t) ^ 2))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "d" + (env "e" * (t) ^ 2))) ^ (m - 1) = P
      generalize Real.arctan (env "c" * t) = Z
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #103: raising `q` by 1. -/
theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * x ^ 2 = 0 ∨ P.powDefined (1 + c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real

end

end OSR.Rubi
