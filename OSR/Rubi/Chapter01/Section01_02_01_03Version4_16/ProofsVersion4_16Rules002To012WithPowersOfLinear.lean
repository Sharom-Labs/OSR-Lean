module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (f + g x)/(a + b x + c x^2), when c ≠ 0 -/
def rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "x")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "g"))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9104
  description := "∫ (d + e x) (f + g x)/(a + b x + c x^2), when c ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#11"

/-- ∫ (d + e x) (f + g x)/(a + c x^2), when c ≠ 0 -/
def rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "x")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "c", "d", "e", "f", "g"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 9105
  description := "∫ (d + e x) (f + g x)/(a + c x^2), when c ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.body rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.result rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢
    first | done | exact hw | tauto
  · simp only [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.result) =
        fun w => ((((env "e" * env "g") * w) * (env "c")⁻¹) + ((1 * (env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring)

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.body rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.result rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0] at hw ⊢
    first | done | exact hw | tauto
  · simp only [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.result) =
        fun w => ((((env "e" * env "g") * w) * (env "c")⁻¹) + ((1 * (env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring)

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.Holds .real := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate.Holds .complex := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #2: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #3: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.body rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #4: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule004XPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #9: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.body rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #10: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule010LinearPowerTimesLinearTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction, rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReduction, rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule012TwoLinearsOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction, rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by simp)
    rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReduction, rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by simp)
    rubi01_02_01_03Version4_16Rule011TwoLinearsOverQuadraticReductionNondegenerate_holds_real_integer_exponents
