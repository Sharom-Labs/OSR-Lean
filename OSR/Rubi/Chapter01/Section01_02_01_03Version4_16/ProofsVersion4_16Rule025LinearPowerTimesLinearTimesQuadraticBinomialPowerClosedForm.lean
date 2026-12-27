module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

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

/-- RUBI 1.2.1.3 #25 when c (m + 2 p + 2) ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7250
  description := "RUBI 1.2.1.3 #25 when c (m + 2 p + 2) ≠ 0 and e ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #25** with `c (m + 2 p + 2) ≠ 0` and `e ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 2)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h2 : env "m" * (env "d" * env "g" + env "e" * env "f") + 2 * env "e" * env "f" * (env "p" + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → (env "d" + env "e" * w) ≠ 0) → (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨h1, fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result =
        env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result) =
        fun w => env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (k : 𝕜) * (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) = (k : 𝕜) * (env "d" + env "e" * t) ^ k := by
      rcases em (k = 0) with h0 | h0
      · subst h0; simp
      · have h' : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "g")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z at key ⊢
    generalize (env "d" + env "e" * t) ^ k = X at key ⊢
    simp only [hm, hp] at h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    linear_combination (env "g" * env "e" * Y * env "c" * (env "e" * t - env "d")) * key +
      (env "g" * (k : 𝕜) * env "e" * Y * Z) * h1 - (env "c" * env "e" * X * Y) * h2

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #25: the case `b = 0` of #24. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + c * k0 * U * W
    * hm

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
