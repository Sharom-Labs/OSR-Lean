module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked) -/
def rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "c", "e", "f", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 9082
  description := "rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting with NeQ[e, 0]; NeQ[f, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.6 #10** with `e ≠ 0` and `f ≠ 0`: `x (a + c x²) = (a/e + c x/f) (e x + f x²)`. -/
theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "e" ^ 2 + env "a" * env "f" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hQ : ∀ w : 𝕜, w * (env "a" + env "c" * w ^ 2) = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) * (env "e" * w + env "f" * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "e")⁻¹ * (env "f")⁻¹) * h1 +
      (-env "a" * w + w ^ 2 * env "c" * env "e" * (env "f")⁻¹) * hei +
      (-env "c" * w ^ 3 + w ^ 2 * env "a" * env "f" * (env "e")⁻¹) * hfi
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq' : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkpq : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hp, hq']; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (k < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp, hkq, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) ≠ 0) ∧ (k + q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h2' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hB0 => ?_⟩
    by_cases hq : q < 0
    · exact h3' hq hB0
    · exact mul_ne_zero (h1' (by omega)) (h2' (by omega)) (by rw [hQ w, hB0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkp, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two, he, hf]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "e" * t + env "f" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hB0 : (env "e" * t + env "f" * t ^ 2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) hB0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.1 (by omega)) (by rw [hQ t, hB0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hB0
    have e1 : t ^ k * (env "a" + env "c" * t ^ 2) ^ k = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * t) ^ k * (env "e" * t + env "f" * t ^ 2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "e" * t + env "f" * t ^ 2) ^ (k + q) = (env "e" * t + env "f" * t ^ 2) ^ k * (env "e" * t + env "f" * t ^ 2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, eval, hkp, hkq, hkpq, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "e" * t + env "f" * t ^ 2) ^ q) * e1

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #10: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents
