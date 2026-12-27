module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.RealPowerValues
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

/-- RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 7130
  description := "RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #2** with `d f (n + p + 2) ≠ 0`. -/
theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hK : env "d" * env "f" * (env "n" + env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" * env "f" * (env "n" + env "p" + 2) +
      -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body →
      (j < 0 → env "c" + env "d" * w ≠ 0) ∧ (q < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → env "c" + env "d" * w ≠ 0) → (q < 0 → env "e" + env "f" * w ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn1, hkp1, Toolkit.toInt_neg_one, hK]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result =
        env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn1, hkp1, Toolkit.toInt_neg_one, mul_assoc]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t) * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result) =
        fun w => env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ from funext hE]
    have hC : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hE1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).const_mul
          (env "b")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hC0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    rw [hn, hp] at hK heq ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hK]
    linear_combination (-(X * Y)) * heq

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #3: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.1.3 #1: `(a + b x)^m (c + d x)^m = (a c + b d x²)^m` for an integer `m`, where
`b c + a d = 0`. -/
theorem rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting_holds_real : rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.conditions
    rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.body rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.result
      rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.integrals
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "e" = e, env "f" = f at *
  simp only [K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff] at *
  obtain ⟨hbc, hnm, ⟨k, hk⟩, -⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hk
  subst hnm
  subst hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have e1 : ∀ x : ℝ, a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := fun x => by
    linear_combination (-x) * hbc
  have hP : ∀ᶠ x in 𝓝 t, a * c + b * d * x ^ 2 ≠ 0 := (hA.and hC).mono fun x h => by
    rw [e1]
    exact mul_ne_zero (Toolkit.base_ne_zero_of_pow_defined h.1) (Toolkit.base_ne_zero_of_pow_defined h.2)
  refine ⟨⟨hP.mono fun x h => Or.inr ⟨h, k, rfl⟩, hE⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e1]
  simp only [Real.rpow_intCast]
  rw [mul_zpow]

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
/-- #2: a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hCi.self_of_nhds).mul
    (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).const_mul (b * (d * f * (n + p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_03Rule081ThreeLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_03Rule081ThreeLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_03Rule081ThreeLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_03Rule081ThreeLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents
