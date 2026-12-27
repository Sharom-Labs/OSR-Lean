module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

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

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents
