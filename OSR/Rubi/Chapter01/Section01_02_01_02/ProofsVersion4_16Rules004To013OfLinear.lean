module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (a + b x + c x^2)^p, when 2 c (p + 1) ≠ 0 -/
def rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9112
  description := "∫ (d + e x) (a + b x + c x^2)^p, when 2 c (p + 1) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#13"

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.body
      rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, ⟨hc, hp1⟩, -⟩ := hcs
  refine ⟨hF, fun Φ h1 => ⟨⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hc, hp1⟩⟩, Or.inl hc⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (two_ne_zero (α := 𝕜)) hc)
  convert ((hD.const_mul e).mul_const (P.pow (2 * c * (p + 1)) (-1))).add
    (h1.const_mul ((2 * c * d + -(b * e)) * P.pow (2 * c) (-1))) using 1
  generalize P.pow (2 * c * (p + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (2 * c) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  linear_combination (-(X * e * (b + 2 * c * t) * D2)) * hi1 +
    (X * e * (b + 2 * c * t) * (p + 1) * D1 - X * (d + e * t)) * hi2

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase.Holds .real :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase.conditions (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase])

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase.Holds .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase.conditions (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase])

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.Holds .real :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.conditions (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient]) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient])

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.Holds .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.conditions (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient]) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient])

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  have hN2 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN2
  have hN3 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN3
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw ⊢ <;>
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, hN0, hN1, hN2, hN3] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw
    have hQ0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hQ1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hQ1) hQd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => (((env "e" * ((env "a" + (env "b" * w)) + (env "c" * w ^ 2)) ^ (k + 1)) * ((2 * env "c") * (env "p" + 1))⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hQp.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.zpow_add_one_of _ _ hQ0]
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1]
    simp only [h_p] at *
    push_cast
    first | (field_simp; ring)

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.Holds .real := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.Holds .complex := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- #4: a linear factor proportional to the derivative of the quadratic. -/
theorem rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.conditions
      rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.body rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.result := by
  intro env hcs t hQ
  simp [rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hQ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hp, hb⟩ := hcs
  replace hp : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).const_mul
    (d * (b * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero hb hp)
  generalize (b * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
theorem rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.conditions rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.body rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.result
      rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul d).add (h2.const_mul e) using 1
  ring

theorem rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_real : rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.variableExpression, Toolkit.sumExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents
