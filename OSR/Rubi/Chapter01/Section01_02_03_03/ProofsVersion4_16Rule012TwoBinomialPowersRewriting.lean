module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9050
  description := "rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.3 #12** with `d ≠ 0` and `e ≠ 0`: `a + c x²ⁿ = (d + e xⁿ) (a/d + c xⁿ/e)`. -/
theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ (2 * j)) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := fun w => by
    rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    linear_combination (-(w ^ j) * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ j) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ j) * hei - env "a" * hdi - env "c" * (w ^ j) ^ 2 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ (2 * j)) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkn, hkn2, hkm, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkmp, hkp, Toolkit.toInt_neg_one, hd, he]
    refine ⟨⟨h0', fun hkq => ?_⟩, h0', fun hq h0 => h2' hq (by rw [hQ w, h0, mul_zero])⟩
    by_cases hq : q < 0
    · intro h0
      exact h2' hq (by rw [hQ w, h0, zero_mul])
    · exact h1' (by omega)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, eval, hkn, hkn2, hkm, hkp, hkmp, Toolkit.toInt_neg_one]
    have hz : (env "d" + env "e" * t ^ j) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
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
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ j) _ q, zpow_add' hz]
    ring

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.Holds .real :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.Holds .complex :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #12: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`. -/
theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.conditions
      rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body
      rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents
