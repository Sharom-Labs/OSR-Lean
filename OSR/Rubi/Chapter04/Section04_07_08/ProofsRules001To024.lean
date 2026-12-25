module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Toolkit.Provenance
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MiscellaneousTrigonometric
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem Section04_07_08.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.half_I_mul_neg_pi_mul_I : Complex.I/2 * (-((Real.pi:ℂ)*Complex.I)) = (Real.pi:ℂ)/2 := by
  rw [mul_neg,Toolkit.I_div_two_mul_pi_mul_I,neg_neg]

noncomputable def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9133
  description := "∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3) + -(Complex.I / 2 * p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3))
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.I_div_two_mul_pi_mul_I,Section04_07_08.half_I_mul_neg_pi_mul_I, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq

noncomputable def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9134
  description := "∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#12"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3) + Complex.I / 2 * p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3)
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.I_div_two_mul_pi_mul_I,Section04_07_08.half_I_mul_neg_pi_mul_I, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
  exact Complex.I_ne_zero (by linear_combination (3/4:ℂ)*eq)

end

section
open OSR OSR.Calculus Filter Topology

/-- The extra guard is the period of the complex exponential; no imaginary literal is needed. -/
def Section04_07_08.conditionTrigOfLogHasNoMonodromy : Condition :=
  .or (.eq (.var "n") (.int 0))
    (.eq (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.app2 .mul (.var "b") (.var "d")))) (.int 1))

theorem Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (a b c d t : ℂ) (j : ℤ) (hy : c*t^j ≠ 0)
    (guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(b*d))=1) :
    HasDerivAt (fun z => Complex.sin (d*(a+b*Complex.log (c*z^j))))
      (Complex.cos (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t ∧
    HasDerivAt (fun z => Complex.cos (d*(a+b*Complex.log (c*z^j))))
      (-Complex.sin (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t := by
  rcases guard with rfl | hg
  · simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  by_cases hj : j=0
  · subst j
    simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  have ht : t ≠ 0 := by rintro rfl; simp [zero_zpow j hj] at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k,hk⟩ := Toolkit.exists_int_mul_I_eq_of_exp_eq_one (b*d) hg
  obtain ⟨hs,hd⟩ := Toolkit.hasDerivAt_sin_cos_add_mul_log (d*a) (d*b) _ k (by simpa [mul_comm d b] using hk) hy
  have hM := (hasDerivAt_zpow j t (Or.inl ht)).const_mul c
  have algebra (z : ℂ) : z * (d*b/(c*t^j)) * (c*((j:ℂ)*t^(j-1))) = z*(d*(b*((j:ℂ)/t))) := by
    rw [zpow_sub_one₀ ht]
    field_simp [hc,ht,zpow_ne_zero j ht]
  simp only [mul_add,mul_assoc] at *
  constructor
  · exact (hs.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (Complex.cos _))
  · exact (hd.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (-Complex.sin _))

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section04_07_08.complex_zpow_add_one (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem Section04_07_08.mul_div_cancel_of_monomial_ne_zero (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase : CalculusRule := { rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate with
  id := rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.id ++ "PeriodicPhaseCase"
  conditions := rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions ++ [Section04_07_08.conditionTrigOfLogHasNoMonodromy] }

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_complex_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase, hg])
  have hg := guards Section04_07_08.conditionTrigOfLogHasNoMonodromy (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase])
  simp [Section04_07_08.conditionTrigOfLogHasNoMonodromy,Condition.Holds,Defined,eval,FieldInterpretation.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := Section04_07_08.mul_div_cancel_of_monomial_ne_zero _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hMd,hNd⟩ := Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_m, hk_n]
    rw [hEF, Section04_07_08.complex_zpow_add_one _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℂ) + C + S * env "b" * env "d" * (j : ℂ))) * hZ + (Em * S) * hU

def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase : CalculusRule := { rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate with
  id := rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.id ++ "PeriodicPhaseCase"
  conditions := rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions ++ [Section04_07_08.conditionTrigOfLogHasNoMonodromy] }

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_complex_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase, hg])
  have hg := guards Section04_07_08.conditionTrigOfLogHasNoMonodromy (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase])
  simp [Section04_07_08.conditionTrigOfLogHasNoMonodromy,Condition.Holds,Defined,eval,FieldInterpretation.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := Section04_07_08.mul_div_cancel_of_monomial_ne_zero _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hNd,hMd⟩ := Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_m, hk_n]
    rw [hEF, Section04_07_08.complex_zpow_add_one _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℂ) - S * (k : ℂ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_07_08.string_a_ne_x : ("a" : String) ≠ "x" := by decide

theorem Section04_07_08.string_b_ne_x : ("b" : String) ≠ "x" := by decide

theorem Section04_07_08.string_d_ne_x : ("d" : String) ≠ "x" := by decide

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_n_ne_x, hk] at h
  have hn : env "n" = k := (intValue?_eq_some_iff _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  have hDG : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body →
      Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result =
      w * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        -1 * env "b" * env "d" * env "n" * w *
          Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body =
      Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.sin).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (-1 * env "b" * env "d" * env "n")).mul
      hU.cos).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_n_ne_x, hk] at h
  have hn : env "n" = k := (intValue?_eq_some_iff _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  have hDG : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body →
      Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result =
      w * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        env "b" * env "d" * env "n" * w *
          Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body =
      Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.cos).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "n")).mul
      hU.sin).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

theorem Section04_07_08.sin_real_pi_mul_I_ne_zero : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

/-- **Counterexample** over ℂ to `∫ sin(d (a + b log(c xⁿ)))`, at `a = 0`,
`b = c = d = n = 1` and `x = -1`. -/
theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.sin l * 2⁻¹ - w * Complex.cos l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

/-- **Counterexample** over ℂ to `∫ cos(d (a + b log(c xⁿ)))`, at the same
point. -/
theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.cos l * 2⁻¹ + w * Complex.sin l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hT
    have hNd := (Real.hasDerivAt_sin _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℝ) - S * (k : ℝ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus

/-- integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_real_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result from rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hT
    have hNd := (Real.hasDerivAt_cos _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℝ) + C + S * env "b" * env "d" * (j : ℝ))) * hZ + (Em * S) * hU

end

section
open OSR OSR.Calculus

/-- integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_real_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result from rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9054
  description := "rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#13"

/-- rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9072
  description := "rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#14"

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.complex_sin_pi_mul_I_ne_zero : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

theorem Section04_07_08.cos_real_pi_mul_I_ne_zero : Complex.cos (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos Real.pi).ne'

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand sin²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem sinPowLog_counterexample_complex). -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result
    rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand cos²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem cosPowLog_counterexample_complex). -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result
    rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (-5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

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

/-- `∫ sin(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body
    rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hC).mul
        hSp1).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(S ^ (j + 2))) * hI +
        (-J * (q * X * S ^ (j + 1) * C + X ^ 2 * n * q * S ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * C ^ 2 * S ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * S ^ j) * hpy

/-- `∫ cos(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body
    rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul hSp1).mul
        hS).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(C ^ (j + 2))) * hI +
        (-J * (-(q * X * C ^ (j + 1) * S) + X ^ 2 * n * q * C ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * S ^ 2 * C ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * C ^ j) * hpy

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.8 #13** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m sin(d (a + b log (c xⁿ)))^p`. -/
theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.result rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, ep2, ep2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (-1 * env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := mul_intCast_div_self_of_monomial_pos _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hu
    have hNd := (Real.hasDerivAt_cos _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := Toolkit.zpow_add_one_of _ _ hEt
    have hM0 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (-Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) - C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(S^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

/-- **4.7.8 #14** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m cos(d (a + b log (c xⁿ)))^p`. -/
theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, ep2, ep2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := mul_intCast_div_self_of_monomial_pos _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hu
    have hNd := (Real.hasDerivAt_sin _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := Toolkit.zpow_add_one_of _ _ hEt
    have hM0 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) + S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(C^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #13: lowering `p` by 2. -/
theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.body rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.8 #14: lowering `p` by 2. -/
theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

end

end OSR.Rubi
