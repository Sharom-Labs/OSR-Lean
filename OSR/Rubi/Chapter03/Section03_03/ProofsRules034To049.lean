module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To057
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="f" ∨ s="e" ∨ s="n" ∨ s="c" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ x^m (a + b log(c (d + e x)^n)) (f + g log(c (d + e x)^n)), when m + 1 ≠ 0 and n ≠ 0 -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9301
  description := "∫ x^m (a + b log(c (d + e x)^n)) (f + g log(c (d + e x)^n)), when m + 1 ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#39"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="n" ∨ s="m" ∨ s="f" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ log(f x^m) (a + b log(c (d + e x)^n))/x, when 2 m ≠ 0 and n ≠ 0 -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9291
  description := "∫ log(f x^m) (a + b log(c (d + e x)^n))/x, when 2 m ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#29"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate rfl rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.2 ^ 2 * p.2 * (1 / 2) + -(1 / 2 * ((p.1 + 1) * k "I1"))
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply pow_ne_zero 3 nonzero
    linear_combination eq
  · intro i hi
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate] at hi
    subst i
    rfl

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="f" ∨ s="g" ∨ s="n" ∨ s="e" ∨ s="c" ∨ s="m" ∨ s="a" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (g x)^q log(f x^m) (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0 -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9304
  description := "∫ (g x)^q log(f x^m) (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#30"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -p.1
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    rcases hi with rfl | rfl <;> rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.powerLogMonomialLogLinearNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate "_constant_log_product" Toolkit.conditionsZeroLinearInLogOrConstantIntegrand

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase`, stated through its shared definition. -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { Section03_03.powerLogMonomialLogLinearNondegenerateRestricted with id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase" }

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsZeroLinearInLogOrConstantIntegrand := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq] at hh
  have cq := (intValue?_eq_some_iff _ _).1 hq
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have nextq : intValue? (env "q"+1) = some (jq+1) := (intValue?_eq_some_iff _ _).2 (by rw [cq]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[1]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g1
  have g2 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[2]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g2
  have g3 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[3]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g3
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues,dd,g1,g2,g3] at hv ⊢
    all_goals grind
  · have cases := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    rcases cases with hz|ho
    · have ch := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp hz
      simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [Toolkit.variableExpression,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Toolkit.conditionLogarithmFactorIsZero,Condition.Holds,Defined,eval,hq,hm,hn,nextq] at ch
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues]
      rcases ch with ⟨ha,hb⟩|⟨he,h⟩
      · simp [ha,hb,hasDerivAt_const]
      · have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
          simpa [FieldInterpretation.complex,hn] using h.2
        simp [he,zero,hasDerivAt_const]
    · have ch := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp ho
      simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Condition.Holds,Defined,eval] at ch
      obtain ⟨hm0,tail⟩ : env "m"=0 ∧ (env "f"=1 ∨ env "e"=0 ∨ env "b"=0) := by tauto
      have j0 : jm=0 := by exact_mod_cast (cm.symm.trans hm0)
      have h := slopes _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals[1]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,j0] at h
      have ht := source.self_of_nhds
      have baseOK : env "g"*t ≠ 0 ∨ 0 ≤ jq+1 := by simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq] at ht; by_cases h : jq+1 < 0 <;> grind
      have hk : (jq:ℂ)+1 ≠ 0 := by simpa [cq] using g1.2
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues,hm0,j0]
      rcases tail with hf|he|hb
      · simp [hf] at h ⊢
        have J := h.const_mul (-(env "b"*env "e"*env "n"*((env "q"+1)⁻¹*(env "g")⁻¹)))
        simpa [neg_mul] using J
      · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "g") t (Complex.log (env "f")*(env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))) jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [he]; ring) | (simpl [he]; ring)
      · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "g") t (Complex.log (env "f")*env "a") jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [hb]; ring) | (simpl [hb]; ring)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.powerTwoLogLinearNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate "_constant_log_polynomial" Toolkit.conditionsConstantLogarithmOrProportionalLinears

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase`, stated through its shared definition. -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { Section03_03.powerTwoLogLinearNondegenerateRestricted with id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase" }

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show Section03_03.powerTwoLogLinearNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.powerTwoLogLinearNondegenerateRestricted.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsConstantLogarithmOrProportionalLinears := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq_some_iff _ _).2 (by rw [cm]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[1]! ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,assignmentWithIntegralValues,dd,g1] at hv ⊢
    all_goals grind
  · have cases := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at cases
    simpl [Toolkit.conditionIsZero,Toolkit.conditionVariableIsZero,Condition.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : t ≠ 0 ∨ 0 ≤ jm+1 := by simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm] at ht; grind
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1
    let L (w : ℂ) := Complex.log (env "c"*(env "d"+env "e"*w)^jn)
    have hp (A : ℂ) := Section03.hasDerivAt_const_mul_zpow_succ_div (1:ℂ) t A jm one_ne_zero hmk (by simpa using baseOK)
    have h := slopes _ (show rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals[0]! ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,nextm] at h
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,nextm,assignmentWithIntegralValues]
    rcases cases with he|⟨hg,hs⟩
    · have J := hp ((env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))*(env "f"+env "g"*Complex.log (env "c"*(env "d")^jn)))
      simpa [he,cm,mul_assoc] using J
    · have prod (u : ℂ) : (env "a"+env "b"*u)*(env "f"+env "g"*u) = env "a"*env "f" := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        linear_combination u*hs+u^2*bz
      have slope0 : HasDerivAt (Φ "I1") 0 t := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        simpa [hs,show 2*env "b"*env "g"=0 by rw [mul_assoc,bz,mul_zero]] using h
      have J := (hp (env "a"*env "f")).add (slope0.const_mul (-env "e"*env "n"*(env "m"+1)⁻¹))
      convert J using 1
      · funext w; simp only [one_mul,cm,Pi.add_apply]; rw [mul_assoc (_ ^ _),prod]; ring
      · simp [one_mul]; rw [mul_assoc (_ ^ _),prod]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.logMonomialLogLinearOverXNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate "_zero_log_factor" Toolkit.conditionsZeroLogarithmFactorOfLinear

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase`, stated through its shared definition. -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase : CalculusRule := { Section03_03.logMonomialLogLinearOverXNondegenerateRestricted with id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase" }

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase_holds_complex_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase.Holds .complex := by
  show Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsZeroLogarithmFactorOfLinear := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,zz,zero_zpow jn nn] at hx
  have g0 := old _ (show rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions[0]! ∈ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Condition.Holds,Defined,eval] at g0
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,assignmentWithIntegralValues,dd,g0] at hv ⊢
    all_goals grind
  · have choice := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [Toolkit.variableExpression,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Toolkit.conditionLogarithmFactorIsZero,Condition.Holds,Defined,eval,hm,hn] at choice
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hm,hn,assignmentWithIntegralValues]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨he,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
        simpa [FieldInterpretation.complex,hn] using h.2
      simp [he,zero,hasDerivAt_const]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n

  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hj0 : j ≠ 0 := by intro h; apply hA0; rw [h_m, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hwne : ∀ w : ℝ, 0 < env "f" * w ^ j → w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow j hj0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body →
      0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨h.1.1.2, h.1.2.2⟩ | exact ⟨h.1.1.2, h.1.2.2.2⟩ | exact ⟨h.1.1.2, h.1.2⟩ | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, h1, h2, hDne w h2, hwne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, h1, h2, hDne w h2, hwne w h1, hA0]
  · simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have ht0 := hwne t hp1'
    have hD0 := hDne t hp2'
    have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "f" * t ^ j) ^ 2 * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body = Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * t⁻¹ := by
      simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "f" * w ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) * (2 * env "m")⁻¹ + -1 * env "b" * env "e" * env "n" * (2 * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hΛp := hΛ
    refine ((((hL1.pow 2).mul hΛp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lm
    generalize Real.log (env "f" * t ^ j) = L1
    simp only [div_eq_mul_inv]
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_n] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase_holds_real_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase.Holds .real := by
  show Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.conditions Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.body Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.result Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals from rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .add (.var "q") (.int 1)) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  have hA2 := hc (.ne (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, hi2] at hA2
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (kq < 0 → env "g" * w ≠ 0) ∧ 0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨fun hk => mul_ne_zero (h.1.1 hk).1 (h.1.1 hk).2, h.1.2.2, h.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1.1 hk).1 (h.1.1 hk).2, h.1.2.2, h.2.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2, h3⟩ := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, h2, h3, hDne w h3]
      first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, h2, h3, hA0, hA1, hA2]
    first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩⟩ | exact ⟨⟨fun hk => right_ne_zero_of_mul (h1 (by omega)), fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩, fun _ => hDne w h3⟩ | (trace_state; sorry)
  · simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hG', hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have hD0 := hDne t hp2'
    have hG0 : (env "g" * t) ≠ 0 ∨ 0 ≤ kq := by
      by_cases h : kq < 0
      · exact Or.inl (hG' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" * t) ≠ 0 ∨ 0 ≤ kq + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * t) ^ (kq + 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * t) ^ (kq + 1) * Real.log (env "f" * t ^ j) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = (env "g" * t) ^ kq * Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    set W := (env "g" * (env "q" + 1))⁻¹ with hW_def
    set V := (env "q" + 1)⁻¹ with hV_def
    have hWg : (env "g" * (env "q" + 1) ^ 2)⁻¹ = W * V := by rw [hW_def, hV_def]; try casesm* _ ∧ _; field_simp
    have hU1 : env "g" * (env "q" + 1) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hU2 : (env "q" + 1) * V = 1 := by rw [hV_def]; exact mul_inv_cancel₀ (by tauto)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => -1 * W * (env "m" * (env "g" * w) ^ (kq + 1) * V + -1 * (env "g" * w) ^ (kq + 1) * Real.log (env "f" * w ^ j)) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) +
          env "b" * env "e" * env "m" * env "n" * (W * V) * Φ "I1" w + -1 * env "b" * env "e" * env "n" * W * Φ "I2" w := by
      funext w
      rw [← hWg]
      simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, hW_def, hV_def, hi2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (kq + 1) _ hG1) ((hasDerivAt_id' t).const_mul (env "g"))
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hIn := ((hGp.const_mul (env "m")).mul_const V).add ((hGp.const_mul (-1)).mul hL1)
    refine ((((hIn.const_mul (-1 * W)).mul hΛ).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.add_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hG0, div_eq_mul_inv (i : ℝ)]
    have hDi : (env "d" + env "e" * t) * (env "d" + env "e" * t)⁻¹ = 1 := mul_inv_cancel₀ hD0
    generalize (env "g" * t) ^ kq = Gq
    generalize Real.log (env "f" * t ^ j) = L1
    generalize (j : ℝ) / t = Z1 at hZ ⊢
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lam
    generalize (env "d" + env "e" * t)⁻¹ = Di at hDi ⊢
    generalize (env "d" + env "e" * t) = D at hDi ⊢
    clear_value W V
    simp only [h_q, h_m, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (Gq * L1 * Lam) * hU1 + (-Gq * Lam * (j : ℝ) * W * env "g") * hU2 + (Gq * Lam * W * env "g") * hZ

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.conditions Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.body Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.result Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨h.1.1, h.2.2⟩ | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, h2, hDne w h2]
    first | done | exact fun h => h1 (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, h2, hA0]
    first | done | exact fun h => h1 (by omega) | exact ⟨fun h => h1 (by omega), fun _ => hDne w h2⟩ | (trace_state; sorry)
  · simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hx', hpos⟩ := hBody t hF.self_of_nhds
    have hD0 := hDne t hpos
    have hx1 : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (hx' (by omega))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k + 1) * (env "b" * env "f" + env "a" * env "g" + 2 * env "b" * env "g" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = t ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * (env "f" + env "g" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => ((((w ^ (k + 1) * (env "a" + (env "b" * Real.log (env "c" * (env "d" + (env "e" * w)) ^ i)))) * (env "f" + (env "g" * Real.log (env "c" * (env "d" + (env "e" * w)) ^ i)))) * (env "m" + 1)⁻¹) + (((((-1) * env "e") * env "n") * (env "m" + 1)⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hA := (hL.const_mul (env "b")).const_add (env "a")
    have hG := (hL.const_mul (env "g")).const_add (env "f")
    have hX := hasDerivAt_zpow (k + 1) t hx1
    refine ((((hX.mul hA).mul hG).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    generalize Real.log (env "c" * (env "d" + env "e" * t) ^ i) = L
    simp only [div_eq_mul_inv]
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_n] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show Section03_03.powerTwoLogLinearNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.powerTwoLogLinearNondegenerateRestricted.conditions Section03_03.powerTwoLogLinearNondegenerateRestricted.body Section03_03.powerTwoLogLinearNondegenerateRestricted.result Section03_03.powerTwoLogLinearNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "k") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "n", "p", "r", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19646
  description := "RUBI 3.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#37"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction with NeQ[Multiply[2, m], 0]; NeQ[n, 0] -/
def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9292
  description := "rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction with NeQ[Multiply[2, m], 0]; NeQ[n, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#31"

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_p; simp only [h_p] at g_p; exact ord _ _ (by simpa using g_p)
  have ep1 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hp0 : ¬ kp < 0 := by omega
  have hp1 : ¬ kp - 1 < 0 := by omega
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hj0 : j ≠ 0 := by intro h; apply hA0; rw [h_m, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hwne : ∀ w : ℝ, 0 < env "f" * w ^ j → w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow j hj0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body →
      0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1] at h
    first | exact ⟨h.1.1.2, h.1.2.2⟩ | exact ⟨h.1.1.2, h.1.2.2.2⟩ | exact ⟨h.1.1.2, h.1.2⟩ | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1, h1, h2, hDne w h2, hwne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1, h1, h2, hDne w h2, hwne w h1, hA0]
  · simp only [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have ht0 := hwne t hp1'
    have hD0 := hDne t hp2'
    have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "f" * t ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body = Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp * t⁻¹ := by
      simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "f" * w ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ kp * (2 * env "m")⁻¹ + -1 * env "b" * env "e" * env "n" * env "p" * (2 * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow kp _ (Or.inr (by omega))) hΛ
    refine ((((hL1.pow 2).mul hΛp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    rw [show (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) = Lk
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lm
    generalize Real.log (env "f" * t ^ j) = L1
    simp only [div_eq_mul_inv]
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ d + e x`, up to identities on 2 subterms. -/
theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "e" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hzd : env "d" ≠ 0 := by
        simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l"))) (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))), ("y2", (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "d" "e")] (rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "d") (.int (-1))))), ("y2", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "e") (.int (-1))))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil))
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (-w) * hr0
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Defined, eval, hm1, hd, hzd])

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #28: rewriting as the same integral. -/
theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_03Rule036LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.3 #32: rewriting as the same integral. -/
theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.3 #36: rewriting as the same integral. -/
theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #31: lowering `p` by 1. -/
theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => f * P.pow v m) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).fun_pow 2).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbd.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbc.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (f * P.pow t m) = ln2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz3 hz5
  grind

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real : rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.3 #37: rewriting as another integral. -/
theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (k * x * d⁻¹) r :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (k * (d + e * t) * d⁻¹) r
      have hw := hba.self_of_nhds
      rw [show k + l * t = k * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
      have hw := hbe.self_of_nhds
      rw [show i + j * t = (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa1 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  have hu6 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (h * P.pow
    ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m) :=
    ((K.hasDerivAt_comp_div (f := fun x => (e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹)
      (by
        show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
        rw [hsa1]
        exact hbe.self_of_nhds) ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m)
      rw [hsa1]
      exact hbf.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : k * (d + e * t) * d⁻¹ = k + l * t := by
    field_simp
    grind
  have ha2 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hu6 hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow (i + j * t) m = W4 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz5 : i + j * t = z5 at *
  field_simp

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution` with the condition `e g - d h = 0` for the list's `e f - d g = 0`. -/
def rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected : CalculusRule := { rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with
  id := rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.id ++ "Corrected"
  conditions := .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "d")) (.var "h"))) (.int 0) :: rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.conditions.tail }

/-- RUBI 3.3 #33: `g + h x = g (d + e x)/d` if `e g = d h`. -/
theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.conditions rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.body
      rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.result rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.integrals rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected, rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hg, -, -, -, -, -, hd, he, -⟩ := hcs
  have key : ∀ v, g + h * v = g * (d + e * v) * d⁻¹ := fun v => by
    field_simp
    linear_combination -v * hg
  have hu : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  have tr : ∀ {Q : 𝕜 → Prop}, (∀ᶠ v in 𝓝 t, Q (d + e * v)) → ∀ᶠ u in 𝓝 (d + e * t), Q u := by
    intro Q h
    have hc : Tendsto (fun u => (u - d) * e⁻¹) (𝓝 (d + e * t)) (𝓝 t) := by
      have : ContinuousAt (fun u => (u - d) * e⁻¹) (d + e * t) := by fun_prop
      have e1 : (d + e * t - d) * e⁻¹ = t := by field_simp; ring
      simpa only [ContinuousAt, e1] using this
    refine (hc.eventually h).mono fun u hu => ?_
    rwa [show d + e * ((u - d) * e⁻¹) = u by field_simp; ring] at hu
  simp only [key] at *
  casesm* _ ∧ _
  refine ⟨?_, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | exact tr (by assumption) | tauto
  · refine ((h1.comp t hu).const_mul e⁻¹).congr_deriv ?_
    field_simp

theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_real : rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.HoldsForAllExponents .real :=
  rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_complex : rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.HoldsForAllExponents .complex :=
  rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.result
        rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.body rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.result rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨(L.pow.ne_zero _ _ H10), ⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨H8, H9⟩, H10, H11⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule034LogOfXPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.body rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.body rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize (a + b * X3) ^ k1 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize (a + b * X3) ^ k1 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents
