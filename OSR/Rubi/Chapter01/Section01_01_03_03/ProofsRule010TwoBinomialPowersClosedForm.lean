module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 3130
  description := "RUBI 1.1.3.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #8** with `a * c ≠ 0`. -/
theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hA : env "a" * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))
      (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hsum : env "n" * (env "p" + env "q" + 2) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "n")
      (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0))
      (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a" * env "d" * (env "p" + 1) +
      env "b" * env "c" * (env "q" + 1) = 0 := by
    have h := hc (.eq (.app2 .add
      (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1)))
      (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1))))
      (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkq] at h
  have hn : env "n" = (n : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hkq1 : I.toInt? (env "q" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body →
      (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, hkq] at h
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hDG : ∀ w, (n < 0 → w ≠ 0) →
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) →
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
    intro w hx hu hv
    simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one, hA]
    exact ⟨⟨fun hn => hx hn, fun hp => hu (by omega)⟩,
      ⟨fun hn => hx hn, fun hq => hv (by omega)⟩⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result =
        w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t ^ n) ^ p * (env "c" + env "d" * t ^ n) ^ q := by
      simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, eval, hkn, hkp, hkq]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result) =
        fun w => w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hv0 : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have hkey : (n : 𝕜) * t ^ (n - 1) * t = (n : 𝕜) * t ^ n := by
      rcases em (n = 0) with h | h
      · subst h; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases h' : n < 0
          · exact Or.inl (ht.1 h')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a" + env "b" * w ^ n)
        (env "b" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    have hV : HasDerivAt (fun w => env "c" + env "d" * w ^ n)
        (env "d" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "d")).const_add (env "c")
    refine (((((hasDerivAt_id' t).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_)
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0]
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    generalize (env "a" + env "b" * T) ^ p = P
    generalize (env "c" + env "d" * T) ^ q = Q
    rw [hn] at hsum
    rw [hp, hq] at hsum hcoef
    push_cast at hsum hcoef ⊢
    have hAi : (env "c")⁻¹ * (env "a")⁻¹ = (env "a" * env "c")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (P * Q * ((↑p + 1) * env "b" * (env "c" + env "d" * T) +
        (↑q + 1) * env "d" * (env "a" + env "b" * T))) * hkey +
      (P * Q * T * (env "a" * env "d" + env "b" * env "c" + env "b" * env "d" * T)) * hsum -
      (P * Q * (↑n) * T) * hcoef

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #8: one antiderivative factor, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, h1, h2, ⟨ha, hc⟩⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul ((a * c)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-U * V * (y * (a * d + b * c) + y ^ 2 * b * d)) * h1 + (U * V * n * y) * h2

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_real : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule010TwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule010TwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm, rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_03Rule010TwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule010TwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents
