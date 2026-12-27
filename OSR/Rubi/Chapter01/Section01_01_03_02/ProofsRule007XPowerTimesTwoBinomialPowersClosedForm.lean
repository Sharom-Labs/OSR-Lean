module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules108To113OfXPowerBySubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 3090
  description := "RUBI 1.1.3.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#7"

end

section
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology

/-- The coefficient identity needed after differentiating the product. -/
theorem Section01_01_03_02.binomial_product_derivative_coefficient_identity {K : Type} [CommRing K]
    (a1 a2 b1 b2 x m n p : K)
    (hcross : a2 * b1 + a1 * b2 = 0)
    (hexp : m + 1 + 2 * n * (p + 1) = 0) :
    (m + 1) * (a1 + b1 * x) * (a2 + b2 * x) +
      n * (p + 1) * x *
        (b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x)) =
      (m + 1) * a1 * a2 := by
  linear_combination ((m + 1) * x + n * (p + 1) * x) * hcross +
    b1 * b2 * x ^ 2 * hexp

end

section
open OSR.Toolkit
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.2 #7 with its denominator required to be nonzero. -/
theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hd : env "a1" * env "a2" * env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1))
    (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0))
    (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] at heq
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : K) ≠ 0 := by
    intro h
    apply heq.1
    rw [hn, h]
  have hqj : (k : K) + 1 + 2 * j * ((q : K) + 1) = 0 := by
    have h := heq.2
    rw [hm, hn, hp] at h
    field_simp at h
    linear_combination h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body →
      (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
      (q < 0 → env "a1" + env "b1" * w ^ j ≠ 0) ∧
      (q < 0 → env "a2" + env "b2" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body →
      Defined I (Function.update env "x" w) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
    intro w h
    obtain ⟨hc, hx, hu, hv⟩ := hD w h
    simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨⟨fun h => hc (by omega), hx, fun h => hu (by omega)⟩,
      hx, fun h => hv (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result =
      (env "c" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ j) ^ (q + 1) *
        (env "a2" + env "b2" * w ^ j) ^ (q + 1) *
        (env "a1" * env "a2" * env "c" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body =
      (env "c" * t) ^ k * (env "a1" + env "b1" * t ^ j) ^ q *
        (env "a2" + env "b2" * t ^ j) ^ q := by
      simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result) =
      fun w => (env "c" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ j) ^ (q + 1) *
        (env "a2" + env "b2" * w ^ j) ^ (q + 1) *
        (env "a1" * env "a2" * env "c" * (env "m" + 1))⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hct : env "c" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hct1 : env "c" * t ≠ 0 ∨ 0 ≤ k + 1 := hct.imp_right (by omega)
    have hx0 : t ≠ 0 ∨ 0 ≤ j := hx.imp_right (by omega)
    have hu1 : env "a1" + env "b1" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := hu.imp_right (by omega)
    have hv1 : env "a2" + env "b2" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := hv.imp_right (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by rw [← Toolkit.zpow_add_one_of _ _ hx, sub_add_cancel]
    have hU := ((hasDerivAt_zpow j t hx0).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow j t hx0).const_mul (env "b2")).const_add (env "a2")
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct1)
      ((hasDerivAt_id' t).const_mul (env "c"))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu1) hU)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv1) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct, Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv]
    generalize (env "c" * t) ^ k = C
    generalize (env "a1" + env "b1" * t ^ j) ^ q = U
    generalize (env "a2" + env "b2" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hd ⊢
    push_cast at hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (C * U * V * env "c" * T * t * ((k : K) + 1 + (j : K) * ((q : K) + 1))) * hcross +
      (C * U * V * env "c" * env "b1" * env "b2" * T ^ 2 * t ^ 2) * hqj

theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase
  _root_.OSR.Toolkit.scaledMonomialPowerTimesScaledBinomialPower _root_.OSR.Toolkit.twoBinomialPowersWithPMinusOne _root_.OSR.Toolkit.xTimesBinomialPowerTimesReciprocalExponent
  _root_.OSR.Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP _root_.OSR.Toolkit.reciprocalOfMPlusOnePlusNTimesP _root_.OSR.Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne _root_.OSR.Toolkit.halfLogarithmOfSquare
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #7: an elementary antiderivative for `m + 1 = -2 n (p + 1)` when `a2 b1 + a1 b2 = 0`. -/
theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ⟨hn, hm⟩, -, ⟨⟨ha1, ha2⟩, hc⟩, hm1⟩ := hcs
  have hn2 := hn.elim (mul_ne_zero (two_ne_zero (α := 𝕜))) (K.ne_zero _ _)
  have hm' : m + 1 = -(2 * n * (p + 1)) := by
    linear_combination 2 * n * hm - (m + 1) * mul_inv_cancel₀ hn2
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    ((K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds))).const_mul (a1 * a2 * c * (m + 1))⁻¹
      using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (c * t) m = X
  rw [hm'] at hm1 ⊢
  have hn0 := right_ne_zero_of_mul hn2
  have hp1 : p + 1 ≠ 0 := fun h => hm1 (by simp [h])
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-X * U * W * y) * hrel

theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm, rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_02Rule007XPowerTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents
