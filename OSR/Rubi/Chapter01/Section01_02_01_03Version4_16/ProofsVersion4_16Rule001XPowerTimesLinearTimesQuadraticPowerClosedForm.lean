module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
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

/-- RUBI 1.2.1.3 #1 when c (m + 2 p + 2) ≠ 0 -/
def rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["b", "c", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)]
  priority := 7110
  description := "RUBI 1.2.1.3 #1 when c (m + 2 p + 2) ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #1** with `c (m + 2 p + 2) ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hcK : env "c" * (env "m" + 2 * env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "b" * env "g" * (env "m" + env "p" + 1) +
      -1 * env "c" * env "f" * (env "m" + 2 * env "p" + 2) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) →
      (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hcK]
    exact ⟨h1, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result =
        env "g" * ((env "e" * w) ^ k * (env "b" * w + env "c" * w ^ 2) ^ (q + 1)) *
          (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two, mul_assoc]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "e" * t) ^ k * (env "f" + env "g" * t) * (env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => env "g" * ((env "e" * w) ^ k * (env "b" * w + env "c" * w ^ 2) ^ (q + 1)) *
          (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hu : env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : ((k : ℤ) : 𝕜) * (env "e" * t) ^ (k - 1) * (env "e" * 1) *
        (env "b" * t + env "c" * t ^ 2) = (k : 𝕜) * (env "e" * t) ^ k * (env "b" + env "c" * t) := by
      rcases em (k = 0) with h0 | h0
      · subst h0
        simp
      · have hx1 : env "e" * t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
          · exact Or.inr (by omega)
        rw [show (env "e" * t) ^ k = (env "e" * t) ^ (k - 1) * (env "e" * t) by
          rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).add (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hQ)).const_mul (env "g")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "b" * t + env "c" * t ^ 2) ^ q = V at key ⊢
    generalize (env "e" * t) ^ (k - 1) = Pm at key ⊢
    generalize (env "e" * t) ^ k = C at key ⊢
    rw [hm, hp] at hcK heq ⊢
    push_cast at key ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hcK]
    linear_combination (env "g" * V) * key + (C * V) * heq

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #1: the closed form with a monomial factor. -/
theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, hc, hn⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have hq : HasDerivAt (fun v => b * v + c * v ^ 2) (b + 2 * c * t) t := by
    simpa using hasDerivAt_trinomial 0 b c t
  have h := ((K.hasDerivAt_const_mul_pow_div hD0).mul (hasDerivAt_pow_add_one K hQ0 hq)).const_mul
    (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k at hk ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (e * t) m = U, P.pow (b * t + c * t ^ 2) p = W
  generalize (e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk - k * U * W * h0 -
    g * k * m * U * W * (b + c * t) * hDi

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm, rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule001XPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents
