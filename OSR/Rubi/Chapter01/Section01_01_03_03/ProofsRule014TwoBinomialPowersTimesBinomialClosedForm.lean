module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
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

/-- integration.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a1") (.var "a2")) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)]
  priority := 5010
  description := "RUBI 1.1.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #11** with `a1 * a2 ≠ 0`. -/
theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hA : env "a1" * env "a2" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcoef : env "a1" * env "a2" * env "d" +
      -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2"))
        (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))
          (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hhalf : env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
      (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate])
    have h' : (2 : 𝕜) ≠ 0 ∧ env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
      simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] using h
    exact h'.2
  rcases hkr : I.toInt? (env "non2") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hr : env "non2" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hj : j = 2 * k := by
    have hcast : (j : 𝕜) = 2 * (k : 𝕜) := by
      rw [hr, hn] at hhalf
      calc
        (j : 𝕜) = 2 * ((j : 𝕜) * 2⁻¹) := by field_simp
        _ = 2 * (k : 𝕜) := by rw [← hhalf]
    exact_mod_cast hcast
  have hExp : I.toInt? (env "n" * (2 : 𝕜)⁻¹) = some k :=
    (I.toInt?_eq _ _).2 (by rw [hn, hj]; push_cast; field_simp)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body →
      (k < 0 → w ≠ 0) ∧
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) ∧
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hkr, hkn, hkp] at h
    exact ⟨fun hk => h.1.1.1 hk, h.1.1.2, h.1.2.2⟩
  have hDG : ∀ w, (k < 0 → w ≠ 0) →
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) →
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
    intro w hx hu hv
    have htwo : (2 : 𝕜) ≠ 0 := by norm_num
    simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, Defined, eval, hExp, hkp1, Toolkit.toInt_neg_one, hA, htwo]
    constructor
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hu (by omega)
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hv (by omega)
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result =
        env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hExp, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body =
        (env "a1" + env "b1" * t ^ k) ^ q * (env "a2" + env "b2" * t ^ k) ^ q *
          (env "c" + env "d" * t ^ (2 * k)) := by
      simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, eval, hkr, hkn, hkp, hj]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k := by
      by_cases hk : k < 0
      · exact Or.inl (ht.1 hk)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.1 hq)
      · exact Or.inr (by omega)
    have hv0 : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.2 hq)
      · exact Or.inr (by omega)
    have hkey : (k : 𝕜) * t ^ (k - 1) * t = (k : 𝕜) * t ^ k := by
      rcases em (k = 0) with hk | hk
      · subst hk; simp
      · have h' : t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hk' : k < 0
          · exact Or.inl (ht.1 hk')
          · exact Or.inr (by omega)
        rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a1" + env "b1" * w ^ k)
        (env "b1" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b1")).const_add (env "a1")
    have hV : HasDerivAt (fun w => env "a2" + env "b2" * w ^ k)
        (env "b2" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((((hasDerivAt_id' t).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0, Toolkit.zpow_two_mul_eq_mul_self _ _ hx]
    generalize t ^ (k - 1) = R at hkey ⊢
    generalize t ^ k = T at hkey ⊢
    generalize (env "a1" + env "b1" * T) ^ q = P
    generalize (env "a2" + env "b2" * T) ^ q = Q
    rw [hn, hp, hj] at hcoef
    push_cast at hcoef ⊢
    have hAi : (env "a2")⁻¹ * (env "a1")⁻¹ = (env "a1" * env "a2")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (env "c" * (q + 1) * P * Q * env "b1" * (env "a2" + env "b2" * T)) * hkey +
      (env "c" * (q + 1) * P * Q * (env "a1" + env "b1" * T) * env "b2") * hkey +
      (env "c" * P * Q * T * (1 + (q + 1) * k)) * hcross -
      (P * Q * T * T) * hcoef

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #11: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha1, ha2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (U * V * y ^ 2) * h2 - (U * V * c * y * (1 + (p + 1) * N)) * h1

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_complex : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_real : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm, rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_03Rule014TwoBinomialPowersTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents
