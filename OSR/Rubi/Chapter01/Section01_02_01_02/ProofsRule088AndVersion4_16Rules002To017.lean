module

public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To088AndUnreleasedRules129To137AndVersion4_16Rules001To128
public import OSR.Toolkit.TrinomialProducts
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain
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

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.int (.app2 .add (.var "m") (.var "p"))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 18601
  description := "RUBI 1.2.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#2"

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, Toolkit.intValue_real_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkp, emp, Toolkit.intValue_real_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkp, emp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, Toolkit.intValue_complex_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkp, emp, Toolkit.intValue_complex_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkp, emp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0 -/
def rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "d") (.var "I1")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]
  independent := ["a", "c", "d", "e", "p"]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9114
  description := "∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#14"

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
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, hN0, hN1, hN2, hN3] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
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
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hQ1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hQd : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hQ1) hQd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
        fun w => (((env "e" * (env "a" + (env "c" * w ^ 2)) ^ (k + 1)) * ((2 * env "c") * (env "p" + 1))⁻¹) + (env "d" * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hQp.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.zpow_add_one_of _ _ hQ0]
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1]
    simp only [h_p] at *
    push_cast
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.Holds .real := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate.Holds .complex := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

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

theorem rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #14: a linear factor times a power of a binomial quadratic. -/
theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hQ
  simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hQ ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_add_mul_sq a c t)).const_mul
    (e * (2 * c * (p + 1))⁻¹)).add (hΦ.const_mul d)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp)
  generalize (2 * c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk
  grind

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real :
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex :
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #2 (4.16.1): the binomial factors as `(d + e x) (a / d + c x / e)`.  At a non-integer `p`
the conditions `0 < a` and `0 < d` let the power distribute over the factors. -/
theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
  have key : ∀ x : 𝕜, P.powDefined (d + e * x) m → P.powDefined (a + c * x ^ 2) p →
      P.powDefined (d + e * x) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
        P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
          P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    intro x hD hQ
    have hf := add_mul_sq_eq_mul_linear_factors h0 hd he x
    by_cases hp : ∃ n : ℤ, p = n
    · have hs := pow_add_mul_pow_eq_pow_mul_mul_pow K (m := m) hp (K.ne_zero _ _ hD) hf
      obtain ⟨n, rfl⟩ := hp
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hf ▸ K.ne_zero _ _ hQ)), hs⟩
    · have hn : ¬ ∃ n, I.toInt? p = some n := fun h => hp (exists_eq_intCast_of_toInt? h)
      exact S a c d e m p x h0 (h1.resolve_left hn) (h2.resolve_left hn) he hp hD hQ
  have hb := hF.1.and hF.2
  have hDp := hb.mono fun x hx => (key x hx.1 hx.2).1
  have hY := hb.mono fun x hx => (key x hx.1 hx.2).2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [(key t hF.1.self_of_nhds hF.2.self_of_nhds).2.2] at hΦ

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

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

theorem rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule008LinearOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- `rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  rw [hn]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination P.pow (a + b * t + c * t ^ 2) p * k * hs -
    P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- `rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨k, rfl, hk⟩ : ∃ k : 𝕜, m = k + 1 ∧ k = ((2 * n : ℤ) : 𝕜) := by
    refine ⟨m + -1, by ring, ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  simp only [add_neg_cancel_right] at hn ⊢
  rw [hn]; subst hk
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn, K.pow_add_one _ hD0]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * k * hs -
    (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem Section01_02_01_02.powAddLawForNonintegerExponent_real : Toolkit.PowAddLawForNonintegerExponent FieldInterpretation.real PowerExtension.real := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · exact ⟨Or.inl hu, (Real.rpow_pos_of_pos hu _).ne', Real.rpow_add hu _ _⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hn) (hm n)

theorem Section01_02_01_02.powAddLawForNonintegerExponent_complex : Toolkit.PowAddLawForNonintegerExponent FieldInterpretation.complex PowerExtension.complex := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · have h0 := Complex.slitPlane_ne_zero hu
    exact ⟨Or.inl hu, by simp [PowerExtension.complex, Complex.cpow_eq_zero_iff, h0],
      Complex.cpow_add _ _ h0⟩
  · exact absurd ((FieldInterpretation.complex.toInt?_eq _ _).2 hn) (hm n)

/-- `rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .nint (.var "m")] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (E : Toolkit.PowAddLawForNonintegerExponent I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hE := hD.mono fun v hv => E _ _ (2 * p) hm hv
  have hmp : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + 2 * p) :=
    hD.mono fun v hv => (E _ _ (m + 2 * p) hm hv).1
  refine ⟨hmp, fun Φ hΦ => ⟨⟨hQ, hE.mono fun v hv => hv.1, hE.mono fun v hv => Or.inl hv.2.1⟩, ?_⟩⟩
  obtain ⟨hE1, hE2, hE3⟩ := hE.self_of_nhds
  have hDn := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have hrel : (b + 2 * c * t) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc)
    linear_combination (b + 2 * c * t) * h1 + e * h0
  have h := ((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul ((K.hasDerivAt_affine_pow_div hE1).inv hE2)).mul hΦ
  convert h using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hE3]
  generalize P.pow (d + e * t) (2 * p) = V at hE2 ⊢
  generalize P.pow (d + e * t) m = U
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hz : p * W * (b + 2 * c * t) / (a + b * t + c * t ^ 2) * V⁻¹ +
      W * (-(2 * p * e * V / (d + e * t)) / V ^ 2) = 0 := by
    have hVi := mul_inv_cancel₀ hE2
    have hDi := mul_inv_cancel₀ hDn
    have hQi := mul_inv_cancel₀ hQn
    simp only [div_eq_mul_inv, sq, mul_inv]
    generalize V⁻¹ = Vi at hVi ⊢
    generalize (d + e * t)⁻¹ = Di at hDi ⊢
    generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
    clear * - hVi hDi hQi hrel
    grind
  rw [hz]
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_02_01_02.powAddLawForNonintegerExponent_real

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_02_01_02.powAddLawForNonintegerExponent_complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed cube-root ratio where its new bases are off the cut. -/
def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  description := "Quadratic cube-root rewriting away from the new cuts" }

def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = 1`, `d = 0`, near `x = 1`. -/
theorem rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, complex_root_two_defined_iff E, one_mul, inv_three_int_or_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (complex_root_two_defined_iff E _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hne : (4 : ℂ) * c ≠ 0 := mul_ne_zero (by norm_num) hc0
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    .of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    fun ⟨cut1, cut2⟩ => ?_⟩
  have pu : P.powDefined (b + q + 2 * c * t) 3⁻¹ := .inl cut1
  have pv : P.powDefined (b + -1 * q + 2 * c * t) 3⁻¹ := .inl cut2
  have pw : P.powDefined (a + b * t + c * t ^ 2) 3⁻¹ := by assumption
  have fac (x : ℂ) : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + q + 2 * c * x) * (b + -1 * q + 2 * c * x)) := by
    rw [mul_comm (b + q + 2 * c * x), quadratic_discriminant_factors hq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hu (k : ℂ) : HasDerivAt (fun x => k + 2 * c * x) (2 * c) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (2 * c)).const_add k)
  refine ⟨?_, ?_, L.hasDerivAt_product_powers_div_power_eq_zero (inv_ne_zero hne) fac (hu _) (hu _) pu pv pw, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nu := L.alg.ne_zero _ _ pu
  all_goals have nv := L.alg.ne_zero _ _ pv
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · simp only [mul_inv, one_mul]
    generalize P.pow (b + q + 2 * c * t) 3⁻¹ = U at nu ⊢
    generalize P.pow (b + -1 * q + 2 * c * t) 3⁻¹ = V at nv ⊢
    generalize P.pow (a + b * t + c * t ^ 2) 3⁻¹ = W at *
    generalize d + e * t = J at *
    field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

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

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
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
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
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
    rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionNondegenerate_holds_real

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

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents
