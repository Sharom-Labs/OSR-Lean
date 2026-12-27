module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.eq (.app2 .add (.var "m") (.var "p")) (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 18633
  description := "RUBI 1.2.1.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#21"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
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
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, Toolkit.intValue_real_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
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
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) * (env "f" + env "g" * t) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkp, emp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkm, hkkp, Toolkit.intValue_real_two]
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

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate])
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
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, Toolkit.intValue_complex_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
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
    simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) * (env "f" + env "g" * t) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkp, emp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkp, Toolkit.intValue_complex_two]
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #21: the case `b = 0` of #20, also at a non-integer exponent. -/
theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) ∧
      P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x ⟨hD, hQ⟩ => ?_
    by_cases hp : ∃ n, I.toInt? p = some n
    · obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
      have hfac := add_mul_sq_eq_mul_linear_factors h0 hd he x
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)),
        pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD) hfac⟩
    · exact S a c d e m p x h0 (h1.resolve_left hp) (h2.resolve_left hp) he
        (fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).2 hn⟩) hD hQ
  refine ⟨⟨key.mono fun x h => h.1, by tauto, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * key.self_of_nhds.2.2

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents
