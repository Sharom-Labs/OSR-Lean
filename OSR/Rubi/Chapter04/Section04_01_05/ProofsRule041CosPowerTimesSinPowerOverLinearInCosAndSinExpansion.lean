module

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter04.Section04_01_05.Lemmas.ThreeIntegralExpansion
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion_holds_real_integer_exponents : rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion.Holds .real := by
  let R := rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion
  apply Section04_01_05.three_integral_expansion_holds R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  have hm : 0 < km := by simpa [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  have hn : 0 < kn := by simpa [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real,en] using guardn
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion])).2.2
  norm_num [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,eval,FieldInterpretation.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansion,Section04_01_05.leftOperandOrSelf,Section04_01_05.rightOperandOrSelf,Defined,eval,FieldInterpretation.real,em,en,hm0,hn0,hm1,hn1] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := Section04_01_05.sine_cosine_power_split_identity (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))⁻¹) (Real.sin_sq_add_cos_sq _) hd
  rw [← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hm, ← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hn] at eq
  simp only [inv_mul_cancel₀ nz, mul_one] at eq
  (repeat' apply And.intro) <;> first | assumption | (convert eq using 1; ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_01_05Rule041CosPowerTimesSinPowerOverLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 3674
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.int (2)) (.int (-1)))))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.var "x") (.var "m"))), ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  conditions := []
  independent := ["a", "b", "m", "n"]
  priority := 3962
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
