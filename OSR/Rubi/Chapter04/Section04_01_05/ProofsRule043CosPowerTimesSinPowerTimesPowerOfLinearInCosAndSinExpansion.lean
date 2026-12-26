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

theorem rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion_holds_real_integer_exponents : rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion.Holds .real := by
  let R := rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion
  apply Section04_01_05.three_integral_expansion_holds R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (R.integrals[2]!).2
    (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf (Section04_01_05.leftOperandOrSelf R.result))) (Section04_01_05.leftOperandOrSelf (Section04_01_05.rightOperandOrSelf R.result)) (by decide) (by decide) (by decide)
  intro env guards w hw
  obtain ⟨km, hkm⟩ := (guards _ (show R.conditions[1]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have em : env "m" = (km:ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have guardm := (guards _ (show R.conditions[2]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hm : 0 < km := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,em] using guardm
  obtain ⟨kn, hkn⟩ := (guards _ (show R.conditions[3]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have guardn := (guards _ (show R.conditions[4]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hn : 0 < kn := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,en] using guardn
  obtain ⟨kp, hkp⟩ := (guards _ (show R.conditions[5]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have guardp := (guards _ (show R.conditions[6]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  have hp : kp < 0 := by simpa [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real,ep] using guardp
  have hd := (guards _ (show R.conditions[0]! ∈ R.conditions by simp [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion])).2.2
  norm_num [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,eval,FieldInterpretation.real] at hd
  have hm0 : ¬km < 0 := by omega
  have hn0 : ¬kn < 0 := by omega
  have hm1 : ¬km-1 < 0 := by omega
  have hn1 : ¬kn-1 < 0 := by omega
  norm_num [R,rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansion,Section04_01_05.leftOperandOrSelf,Section04_01_05.rightOperandOrSelf,Defined,eval,FieldInterpretation.real,em,en,ep,hm0,hn0,hm1,hn1,hp] at hw ⊢
  have nz : (env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w))) ≠ 0 := by tauto
  have eq := Section04_01_05.sine_cosine_power_split_identity (env "a") (env "b") (Real.cos (env "c" + env "d" * w)) (Real.sin (env "c" + env "d" * w)) ((Real.cos (env "c" + env "d" * w))^(km-1)) ((Real.sin (env "c" + env "d" * w))^(kn-1)) ((env "a" * (Real.cos (env "c" + env "d" * w)) + env "b" * (Real.sin (env "c" + env "d" * w)))^kp) (Real.sin_sq_add_cos_sq _) hd
  rw [← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hm, ← Toolkit.zpow_eq_zpow_sub_one_mul _ _ hn] at eq
  rw [← zpow_add_one₀ nz] at eq
  (repeat' apply And.intro) <;> first | assumption | (intros; assumption) | (convert eq using 1; ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (2)) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "m"), .gt (.int (0)) (.var "m")]
  independent := ["a", "b", "d", "e", "f", "g", "m", "n", "p"]
  priority := 3438
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_05Rule043CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinExpansionCopy : CalculusRule where
  id := "integration.release4173_4_1_5_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (-1)))) (.var "I3"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.int (1)))))), ("I3", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.int (0)) (.var "p")]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 3676
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_12_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .eq (.app2 .add (.var "m") (.var "n")) (.int (0)), .ne (.var "n") (.int (1)), .int (.var "n")]
  independent := ["a", "b", "m", "n", "p"]
  priority := 3964
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Rubi
