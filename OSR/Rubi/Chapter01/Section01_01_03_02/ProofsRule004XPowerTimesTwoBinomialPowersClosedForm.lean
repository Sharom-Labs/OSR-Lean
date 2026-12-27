module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules108To113OfXPowerBySubstitution
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3070
  description := "RUBI 1.1.3.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#4"

end

section
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology

/-- The cross term vanishes under the converted equality condition. -/
theorem Section01_01_03_02.binomial_product_derivative_eq_of_cross_term_zero {K : Type} [CommRing K]
    (a1 a2 b1 b2 t : K) (h : a2 * b1 + a1 * b2 = 0) :
    b1 * (a2 + b2 * t) + b2 * (a1 + b1 * t) = 2 * b1 * b2 * t := by
  linear_combination h

end

section
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.2 #4 with nonzero denominator. -/
theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hd : 2 * env "b1" * env "b2" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2)
      (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))
      (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = 2 * env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n"))
      (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm : I.toInt? (env "m") = some (2 * n - 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmn, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body →
      (2 * n - 1 < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a1" + env "b1" * w ^ n ≠ 0) ∧
      (p < 0 → env "a2" + env "b2" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact ⟨fun hm => h.1.1 (by omega), h.1.2.1, h.1.2.2, h.2.2⟩
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body →
      Defined I (Function.update env "x" w) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
    intro w hw
    obtain ⟨hm, hx, hu, hv⟩ := hD w hw
    simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨⟨hx, fun h => hu (by omega)⟩, ⟨hx, fun h => hv (by omega)⟩⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result =
        (env "a1" + env "b1" * w ^ n) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ n) ^ (p + 1) *
        (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body =
        t ^ (2 * n - 1) * (env "a1" + env "b1" * t ^ n) ^ p *
        (env "a2" + env "b2" * t ^ n) ^ p := by
      simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result) =
      fun w => (env "a1" + env "b1" * w ^ n) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ n) ^ (p + 1) *
        (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hu0 : env "a1" + env "b1" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv0 : env "a2" + env "b2" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow n t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu) hU).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    have zsucc (A : K) (j : ℤ) (h : A ≠ 0 ∨ 0 ≤ j) : A ^ (j + 1) = A ^ j * A := by
      rcases h with h | h
      · exact zpow_add_one₀ h j
      · lift j to ℕ using h
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, zpow_natCast, pow_succ]
    rw [zsucc _ _ hu0, zsucc _ _ hv0]
    have hpow : t ^ (n - 1) * t ^ n = t ^ (2 * n - 1) := by
      by_cases hz : t = 0
      · have hnpos : 0 < n := by
          by_contra h
          exact ht.1 (by omega) hz
        rw [hz, zero_zpow n (by omega), mul_zero, zero_zpow (2 * n - 1) (by omega)]
      · rw [← zpow_add₀ hz]
        congr 1
        omega
    rw [hn, hp] at hd ⊢
    push_cast at hd ⊢
    simp only [add_sub_cancel_right]
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      ((p : K) + 1) * (n : K) * (env "a1" + env "b1" * t ^ n) ^ p *
        (env "a2" + env "b2" * t ^ n) ^ p * t ^ (n - 1) * hcross +
      (2 * env "b1" * env "b2" * (n : K) * ((p : K) + 1) *
        (env "a1" + env "b1" * t ^ n) ^ p * (env "a2" + env "b2" * t ^ n) ^ p) * hpow

theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase
  _root_.OSR.Toolkit.scaledMonomialPowerTimesScaledBinomialPower _root_.OSR.Toolkit.twoBinomialPowersWithPMinusOne _root_.OSR.Toolkit.xTimesBinomialPowerTimesReciprocalExponent
  _root_.OSR.Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP _root_.OSR.Toolkit.reciprocalOfMPlusOnePlusNTimesP _root_.OSR.Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne _root_.OSR.Toolkit.halfLogarithmOfSquare
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #4: an elementary antiderivative for `m = 2 n - 1` when `a2 b1 + a1 b2 = 0`. -/
theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, rfl, -, ⟨⟨hb1, hb2⟩, hn⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
      (2 * b1 * b2 * n * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  have hX2 : P.pow t (2 * n + -1) = P.pow t n * P.pow t n / t := by
    have h := (combine t n n 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [K.pow_add_neg_one _ hN0, show 2 * n = n + n * ((1 : ℤ) : 𝕜) by push_cast; ring, h, zpow_one]
  rw [hX2, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-y * U * W) * hrel

theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule004XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents
