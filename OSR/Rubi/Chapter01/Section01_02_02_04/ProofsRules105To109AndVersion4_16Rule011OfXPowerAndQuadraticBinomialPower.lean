module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9025
  description := "rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2 - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2 - env "b" * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkf : I.toInt? (env "m") with _ | k0
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkf] at h
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "q" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body →
      (k0 < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkf, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkf, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨⟨h0', fun hkq hD0 => ?_⟩, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, eval, hkf, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ 2) _ q, zpow_add' hz]
    ring

theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #73: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #74: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #76: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule108XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #77: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule109XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body
      rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) :=
    by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents
