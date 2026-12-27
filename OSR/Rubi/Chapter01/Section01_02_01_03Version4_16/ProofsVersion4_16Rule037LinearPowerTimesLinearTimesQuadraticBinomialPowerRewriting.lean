module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "g") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "f") (.int 0)),
    .or (.int (.var "p")) (.eq (.var "p") (.int (-1))),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 18647
  description := "RUBI 1.2.1.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:37" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#37"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "g" ≠ 0 := by
    have h := hc (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "f" ^ 2 + env "a" * env "g" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "f" + env "g" * w) *
      (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, Toolkit.intValue_real_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "f" + env "g" * w ≠ 0 ∧ env "a" * (env "f")⁻¹ +
        env "c" * (env "g")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kp + 1 < 0 → env "f" + env "g" * w ≠ 0 := fun h => (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkm, hkkp, ep1, Toolkit.intValue_real_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ km *
        (env "f" + env "g" * t) ^ (kp + 1) *
        (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkm, hkkp, ep1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "f" + env "g" * t ≠ 0 ∧ env "a" * (env "f")⁻¹ +
        env "c" * (env "g")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "f" + env "g" * t) * (env "f" + env "g" * t) ^ kp =
        (env "f" + env "g" * t) ^ (kp + 1) := by
      have := Toolkit.zpow_mul_zpow_of (env "f" + env "g" * t) 1 kp (by
        by_cases hG0 : env "f" + env "g" * t = 0
        · right
          refine ⟨by norm_num, ?_⟩
          by_contra hp; exact (hQLM (hQ (by omega))).1 hG0
        · exact Or.inl hG0)
      rwa [zpow_one, show (1 : ℤ) + kp = kp + 1 by ring] at this
    rw [hfac t, mul_zpow, ← hmerge]
    ring

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "g" ≠ 0 := by
    have h := hc (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "f" ^ 2 + env "a" * env "g" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "f" + env "g" * w) *
      (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, Toolkit.intValue_complex_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "f" + env "g" * w ≠ 0 ∧ env "a" * (env "f")⁻¹ +
        env "c" * (env "g")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kp + 1 < 0 → env "f" + env "g" * w ≠ 0 := fun h => (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkm, hkkp, ep1, Toolkit.intValue_complex_neg_one]
    tauto
  · filter_upwards with w
    simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ km *
        (env "f" + env "g" * t) ^ (kp + 1) *
        (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkm, hkkp, ep1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "f" + env "g" * t ≠ 0 ∧ env "a" * (env "f")⁻¹ +
        env "c" * (env "g")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "f" + env "g" * t) * (env "f" + env "g" * t) ^ kp =
        (env "f" + env "g" * t) ^ (kp + 1) := by
      have := Toolkit.zpow_mul_zpow_of (env "f" + env "g" * t) 1 kp (by
        by_cases hG0 : env "f" + env "g" * t = 0
        · right
          refine ⟨by norm_num, ?_⟩
          by_contra hp; exact (hQLM (hQ (by omega))).1 hG0
        · exact Or.inl hG0)
      rwa [zpow_one, show (1 : ℤ) + kp = kp + 1 by ring] at this
    rw [hfac t, mul_zpow, ← hmerge]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #37: the case `b = 0` of #36. The conditions force `p` to be an integer. -/
theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, hp, hf, hg⟩ := hcs
  replace hp : ∃ n, I.toInt? p = some n :=
    hp.elim id fun h => ⟨-1, h ▸ toInt?_neg_one I⟩
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * f⁻¹ + c * g⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hL : ∀ᶠ x in 𝓝 t, f + g * x ≠ 0 := hQ.mono fun x hx =>
    left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx)
  have hLp : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) := hL.mono fun x hx => by
    exact_mod_cast K.int_defined _ (n + 1) hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_one _ hL.self_of_nhds, K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
