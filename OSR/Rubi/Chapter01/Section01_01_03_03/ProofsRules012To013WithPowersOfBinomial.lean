module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.3 #10 when a ≠ 0 -/
def rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7080
  description := "RUBI 1.1.3.3 #10 when a ≠ 0"
  provenance := Section01_01_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #10** with `a ≠ 0`. -/
theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.conditions rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hbc : env "b" * env "c" + -1 * env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  rw [hn, hp] at heq
  have hj : j ≠ 0 := by
    intro h
    apply hbc
    rw [h] at heq
    push_cast at heq
    linear_combination (-1 : 𝕜) * heq
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, ha]
    exact ⟨fun h => h1 h, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result =
        env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ := by
      intro w
      simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result) =
        fun w => env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine ((((hasDerivAt_id' t).const_mul (env "c")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (-(V * T * t)) * heq

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #10: one antiderivative factor, when the remaining integral vanishes. -/
theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.conditions
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.body
      rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ha⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * a⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (U * y) * hrel

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- #9: raising the exponent of `a + b x^n`, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions
      rubi01_01_03_03Rule012TwoBinomialPowersReduction.body
      rubi01_01_03_03Rule012TwoBinomialPowersReduction.result rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ha, hp, hr, hn0⟩ := hcs
  replace hrel : b * d * (n * (p + q + 2) + 1) = 0 := by
    rcases hrel with (h | h) | h <;> simp [h]
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-(b * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))).add (h1.const_mul
    ((b * c + n * (p + 1) * (b * c + -(a * d))) * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  linear_combination (U * V * y * (a + b * y)) * hrel

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real : rubi01_01_03_03Rule012TwoBinomialPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_complex : rubi01_01_03_03Rule012TwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real_integer_exponents : rubi01_01_03_03Rule012TwoBinomialPowersReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions rubi01_01_03_03Rule012TwoBinomialPowersReduction.body rubi01_01_03_03Rule012TwoBinomialPowersReduction.result rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_03Rule012TwoBinomialPowersReduction.result) (rubi01_01_03_03Rule012TwoBinomialPowersReduction.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_03Rule012TwoBinomialPowersReduction.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have cond1 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[0]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond1
  replace cond1 : env "b" * env "d" * ((n : ℝ) * (p + q + 2) + 1) = 0 := by
    simpa only [mul_eq_zero, or_assoc] using cond1
  have cond2 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[1]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond2
  have cond3 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[2]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond3
  have cond4 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[3]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond4
  have cond5 := hcs (rubi01_01_03_03Rule012TwoBinomialPowersReduction.conditions[4]!) (by simp [rubi01_01_03_03Rule012TwoBinomialPowersReduction])
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at cond5
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_03Rule012TwoBinomialPowersReduction, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption_mod_cast
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, Toolkit.real_zpow_succ_of _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  linear_combination (norm := ring1) P*Q*(t^(n + -1)*t)*
    (env "a"+env "b"*(t^(n + -1)*t)) * cond1

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_complex : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_real : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm_holds_real_integer_exponents : rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedForm, rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate]) (by simp)
    rubi01_01_03_03Rule013BinomialPowerTimesBinomialClosedFormNondegenerate_holds_real_integer_exponents
