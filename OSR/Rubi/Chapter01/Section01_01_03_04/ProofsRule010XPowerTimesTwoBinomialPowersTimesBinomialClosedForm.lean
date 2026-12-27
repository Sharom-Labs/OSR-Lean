module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "e", "m", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5040
  description := "RUBI 1.1.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#15"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.4 #15 with its denominator required to be nonzero. -/
theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hd : env "a1" * env "a2" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a1" * env "a2" * env "d" * (env "m" + 1) +
      -1 * env "b1" * env "b2" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "d")) (.app2 .add (.var "m") (.int 1)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2"))
        (.var "c")) (.app2 .add (.app2 .add (.var "m")
        (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0))
      (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hhalf : env "non2" = env "n" * (2 : K)⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
      (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    have h' : (2 : K) ≠ 0 ∧ env "non2" = env "n" * (2 : K)⁻¹ := by
      simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] using h
    exact h'.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkr : I.toInt? (env "non2") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hr : env "non2" = (k : K) := (I.toInt?_eq _ _).1 hkr
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hj : n = 2 * k := by
    have hcast : (n : K) = 2 * (k : K) := by
      rw [hr, hn] at hhalf
      calc
        (n : K) = 2 * ((n : K) * 2⁻¹) := by field_simp
        _ = 2 * (k : K) := by rw [← hhalf]
    exact_mod_cast hcast
  have hExp : I.toInt? (env "n" * (2 : K)⁻¹) = some k :=
    (I.toInt?_eq _ _).2 (by rw [hn, hj]; push_cast; field_simp)
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → w ≠ 0) ∧
      (p < 0 → env "a1" + env "b1" * w ^ k ≠ 0) ∧
      (p < 0 → env "a2" + env "b2" * w ^ k ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm, hkr, hkn, hkp] at h
    tauto
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      Defined I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
    intro w h
    obtain ⟨he, hx, hu, hv⟩ := hD w h
    have htwo : (2 : K) ≠ 0 := by norm_num
    simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkm1, hExp, hkp1, Toolkit.toInt_neg_one, hd, htwo]
    exact ⟨⟨fun h => he (by omega), hx, fun h => hu (by omega)⟩,
      hx, fun h => hv (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result =
      env "c" * (env "e" * w) ^ (m + 1) * (env "a1" + env "b1" * w ^ k) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ k) ^ (p + 1) *
        (env "a1" * env "a2" * env "e" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkm1, hExp, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body =
      (env "e" * t) ^ m * (env "a1" + env "b1" * t ^ k) ^ p *
        (env "a2" + env "b2" * t ^ k) ^ p * (env "c" + env "d" * t ^ (2 * k)) := by
      simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkm, hkr, hkn, hkp, hj]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result) =
      fun w => env "c" * (env "e" * w) ^ (m + 1) * (env "a1" + env "b1" * w ^ k) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ k) ^ (p + 1) *
        (env "a1" * env "a2" * env "e" * (env "m" + 1))⁻¹ from funext hE]
    have he : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he.imp_right (by omega)
    have hu1 : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hv1 : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ p + 1 := hv.imp_right (by omega)
    have hkey : (k : K) * t ^ (k - 1) * t = (k : K) * t ^ k := by
      rcases em (k = 0) with hk | hk
      · subst hk; simp
      · have h' : t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hk' : k < 0
          · exact Or.inl (ht.2.1 hk')
          · exact Or.inr (by omega)
        rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU := ((hasDerivAt_zpow k t hx).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow k t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv1) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he, Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv, Toolkit.zpow_two_mul_eq_mul_self _ _ hx]
    generalize (env "e" * t) ^ m = E
    generalize (env "a1" + env "b1" * t ^ k) ^ p = U
    generalize (env "a2" + env "b2" * t ^ k) ^ p = V
    generalize t ^ (k - 1) = R at hkey ⊢
    generalize t ^ k = T at hkey ⊢
    rw [hm, hn, hp, hj] at hcoef
    rw [hm] at hd ⊢
    push_cast at hcoef hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (env "c" * (p + 1) * E * U * V * env "e" * env "b1" * (env "a2" + env "b2" * T)) * hkey +
      (env "c" * (p + 1) * E * U * V * env "e" * (env "a1" + env "b1" * T) * env "b2") * hkey +
      (env "c" * E * U * V * env "e" * T * ((m + 1) + (p + 1) * k)) * hcross -
      (E * U * V * env "e" * T * T) * hcoef

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #15: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha1, ha2⟩, -⟩, hm⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2 * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (X * U * V * y ^ 2) * h2 - (X * U * V * c * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_complex : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_real : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule010XPowerTimesTwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents
