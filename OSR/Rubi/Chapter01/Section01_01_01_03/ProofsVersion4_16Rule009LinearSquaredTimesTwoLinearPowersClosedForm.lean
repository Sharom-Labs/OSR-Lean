module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 7240
  description := "RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #9** with `d² f² (n + p + 2) (n + p + 3) ≠ 0`. -/
theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h1 : env "d" * env "f" * (env "n" + env "p" + 2) * (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "b" * env "c" * env "e" + env "a" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)))) + -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body →
      (j < 0 → (env "c" + env "d" * w) ≠ 0) ∧ (q < 0 → (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (j < 0 → (env "c" + env "d" * w) ≠ 0) → (q < 0 → (env "e" + env "f" * w) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩,
      ⟨⟨fun h0 => hW'.1.1.1 (by rw [h0]; ring), fun h0 => hW'.1.1.2 (by rw [h0]; ring)⟩,
        hW'.1.2⟩, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result =
        env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result) =
        fun w => env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hC : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).const_mul (env "b")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hE1)
          (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).mul
        (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "f" * (env "n" + env "p" + 2))).const_add (2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hC0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    simp only [hn, hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (-(X * Y)) * h1

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #9: the square of a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, ⟨⟨hd2, hf2⟩, hs⟩, hr⟩ := hcs
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  have hf : f ≠ 0 := fun h => hf2 (by simp [h])
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have hL := ((hasDerivAt_id' t).const_mul (b * d * f * (n + p + 2))).const_add
    (2 * a * d * f * (n + p + 3) - b * (d * e * (n + 2) + c * f * (p + 2)))
  have h := (((K.hasDerivAt_affine_pow_div hCi.self_of_nhds).mul
    (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).mul hL).const_mul
    (b * (d ^ 2 * f ^ 2 * (n + p + 2) * (n + p + 3))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents
