module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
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

/-- RUBI 1.2.1.3 #20 when d ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7402
  description := "RUBI 1.2.1.3 #20 when d ≠ 0 and e ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#20"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #20** with `d ≠ 0` and `e ≠ 0`: `a + b x + c x² = (d + e x) (a/d + c x/e)`. -/
theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w + env "c" * w ^ 2) = (env "d" + env "e" * w) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := fun w => by
    linear_combination (-w * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w - env "b" * w * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w - env "b" * w) * hei - env "a" * hdi - env "c" * w ^ 2 * hei
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hz : env "d" + env "e" * t ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : env "d" + env "e" * t = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #20: the quadratic factors as `(d + e x) (a / d + c x / e)`. -/
theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD.self_of_nhds) (hfac t)
    (m := m)

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents
