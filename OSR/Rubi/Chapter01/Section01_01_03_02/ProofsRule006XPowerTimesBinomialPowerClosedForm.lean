module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.2 #6 when a c (m + 1) ≠ 0 -/
def rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7070
  description := "RUBI 1.1.3.2 #6 when a c (m + 1) ≠ 0"
  provenance := Section01_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#6"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.conditions rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hn, hs⟩, -, ⟨ha, hc⟩, hm⟩ := hcs
  have hn0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn
  rw [K.pow_neg_one] at hs
  obtain ⟨hFc, hFn, hFA⟩ := hF
  have ht := K.ne_zero _ _ hFn.self_of_nhds
  have hC := K.ne_zero _ _ hFc.self_of_nhds
  have hA := K.ne_zero _ _ hFA.self_of_nhds
  refine ⟨⟨⟨hFc.mono fun v hv => K.defined_add_one hv, hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨ha, hc⟩, hm⟩⟩, ?_⟩
  convert (((K.hasDerivAt_const_mul_pow_sub_one (K.defined_add_one hFc.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_sub_one hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds))).mul_const
    (P.pow (a * c * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_neg_one, K.pow_add_one p hA, K.pow_add_one m hC]
  rw [show P.pow t n = P.pow t (n - 1) * t by rw [← K.pow_add_one _ ht]; ring_nf]
  have hs' : m + 1 + n * (p + 1) = 0 := by
    field_simp at hs; linear_combination hs
  generalize P.pow (c * t) m = X at *
  generalize P.pow (a + b * P.pow t n) p = Y at *
  generalize P.pow t (n - 1) = T at *
  obtain rfl : m = -1 - n * (p + 1) := by linear_combination hs'
  field_simp
  ring

theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.2 #6** with `a c (m + 1) ≠ 0`. -/
theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.conditions rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hac : env "a" * env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1))
    (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] at heq
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : 𝕜) ≠ 0 := hn ▸ heq.1
  have hqj : ((k : 𝕜) + 1) + ((q : 𝕜) + 1) * j = 0 := by
    have h2 := heq.2
    rw [hn, hp, hm] at h2
    field_simp at h2
    linear_combination h2
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.body →
      (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
        (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact h
  have hDG : ∀ w, (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) → (j < 0 → w ≠ 0) →
      (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2 h3
    simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hac]
    exact ⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.result =
        (env "c" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "c" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.body =
        (env "c" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.result) =
        fun w => (env "c" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "c" * (env "m" + 1))⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hct : env "c" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "c" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "c"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "c" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hac ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hac]
    linear_combination (C * V * env "c" * env "b" * T * t) * hqj

theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm_holds_complex : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm_holds_real : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm, rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule006XPowerTimesBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents
