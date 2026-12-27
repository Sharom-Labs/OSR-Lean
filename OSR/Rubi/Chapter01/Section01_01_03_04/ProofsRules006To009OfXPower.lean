module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.4 #14 when a e (m + 1) ≠ 0 -/
def rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7090
  description := "RUBI 1.1.3.4 #14 when a e (m + 1) ≠ 0"
  provenance := Section01_01_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.4 #14** with `a e (m + 1) ≠ 0`. -/
theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hae : env "a" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hbc : env "b" * env "c" + -1 * env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" * (env "m" + 1) +
      -1 * env "b" * env "c" * (env "m" + env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  rw [hm, hn, hp] at heq
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← hm]; exact right_ne_zero_of_mul hae
  have hj : j ≠ 0 := by
    intro h
    apply hbc
    rw [h] at heq
    push_cast at heq
    have : (env "a" * env "d" + -1 * env "b" * env "c") * ((k : 𝕜) + 1) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.1 this with h0 | h0
    · linear_combination (-1 : 𝕜) * h0
    · exact absurd h0 hm1
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body →
      (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
        (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "e" ≠ 0 ∧ w ≠ 0) → (j < 0 → w ≠ 0) →
      (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
    intro w h1 h2 h3
    simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hae]
    exact ⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result =
        env "c" * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "e" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body =
        (env "e" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * (env "e" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "e" * (env "m" + 1))⁻¹ from funext hE]
    have hct : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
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
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "e" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hae ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hae]
    linear_combination (-(C * V * env "e" * T * t)) * heq

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.4 #13: rewriting as the same integral. -/
theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.conditions
      rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.body rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.result
      rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_real : rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_complex : rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #14: one antiderivative factor, when the remaining integral vanishes. -/
theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * y) * hrel

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule006XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_complex : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_real : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm, rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_04Rule009XPowerTimesBinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents
