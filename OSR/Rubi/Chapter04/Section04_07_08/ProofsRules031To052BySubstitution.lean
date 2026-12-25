module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To024
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section01_02_01_02.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_07_08.complex_sinh_half_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

theorem Section04_07_08.halfImaginaryUnit_ne_zero : halfImaginaryUnit≠0 := mul_ne_zero (inv_ne_zero (by norm_num)) Complex.I_ne_zero

theorem Section04_07_08.cos_neg_halfImaginaryUnit_mul_eq_cosh (y : ℂ) : Complex.cos (halfImaginaryUnit*(-1)*y) = Complex.cosh (2⁻¹*y) := by
  rw [←Complex.cos_mul_I,←Complex.cos_neg (2⁻¹*y*Complex.I)]
  congr 1; dsimp [halfImaginaryUnit]; ring

theorem Section04_07_08.sin_neg_halfImaginaryUnit_mul_eq_sinh (y : ℂ) : Complex.sin (halfImaginaryUnit*(-1)*y) = -(Complex.sinh (2⁻¹*y)*Complex.I) := by
  rw [←Complex.sin_mul_I,←Complex.sin_neg]
  congr 1; dsimp [halfImaginaryUnit]; ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked) -/
def rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9014
  description := "rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#47"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump. -/
theorem rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then halfImaginaryUnit else if s="b" then (Real.exp 1 : ℝ) else if s="n" then 1 else 0
  let H := rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals[0]!.2
  let B := eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,env,Section04_07_08.halfImaginaryUnit_ne_zero]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env "x" z) rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [near] with w hw
    norm_num [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate,env,Defined,eval,FieldInterpretation.complex,hw,he]
  have slopes : ∀ i ∈ rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals, HasDerivAt (Φ i.1) (eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := -Complex.cos (halfImaginaryUnit*p.1*(1+p.2))*halfImaginaryUnit⁻¹-p.1*B
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    have ml : Complex.log (Complex.exp 1*w)=1+Complex.log w := by simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    norm_num [P,rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate,eval,assignmentWithIntegralValues,Φ,FieldInterpretation.complex,env,sub_eq_add_neg,ml]
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero Section04_07_08.halfImaginaryUnit_ne_zero
  simp only [Section04_07_08.cos_neg_halfImaginaryUnit_mul_eq_cosh] at eq
  simp only [mul_add,mul_one,mul_neg,Complex.cosh_add,Complex.cosh_neg,Complex.sinh_neg,Section04_07_08.complex_sinh_half_pi_mul_I,Toolkit.complex_cosh_half_pi_mul_I,mul_zero,zero_add] at eq
  have s0 : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero (mul_ne_zero s0 Complex.I_ne_zero) cinv
  linear_combination (-1/2:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked) -/
def rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9119
  description := "rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#48"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump. -/
theorem rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then halfImaginaryUnit else if s="b" then (1:ℂ) else if s="n" then 1 else 0
  let H := rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals[0]!.2
  let B := eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,env,Section04_07_08.halfImaginaryUnit_ne_zero]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env "x" z) rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [near] with w hw
    norm_num [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate,env,Defined,eval,FieldInterpretation.complex,hw,he]
  have slopes : ∀ i ∈ rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals, HasDerivAt (Φ i.1) (eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sin (halfImaginaryUnit*p.1*p.2)*halfImaginaryUnit⁻¹-p.1*B
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    norm_num [P,rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate,eval,assignmentWithIntegralValues,Φ,FieldInterpretation.complex,env,sub_eq_add_neg]
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero Section04_07_08.halfImaginaryUnit_ne_zero
  simp only [Section04_07_08.sin_neg_halfImaginaryUnit_mul_eq_sinh] at eq
  simp only [mul_neg,Complex.sinh_neg,Section04_07_08.complex_sinh_half_pi_mul_I,neg_mul,neg_neg,Complex.I_mul_I] at eq
  apply cinv
  linear_combination (1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment (name : String) : ℂ := if name = "a" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ cos(a x log(b x)) log(b x), when a ≠ 0 -/
def rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", .app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 9136
  description := "∫ cos(a x log(b x)) log(b x), when a ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:46" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#46"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: At z = −1 the logarithm has limiting values ±iπ. With a = i/2 the sine term in the result takes opposite values ±1 before division by a. The affine residual chosen with the prescribed derivative is continuous and vanishes at the witness, so the proposed result is discontinuous. -/
theorem rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .complex := by
  apply not_holds_complex_across_log_cut rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate rfl rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment
  · simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate]
  · norm_num [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment, Complex.I_ne_zero]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := Complex.sin (Complex.I / 2 * p.1 * p.2) * (Complex.I / 2)⁻¹ + -((p.1+1)*k "I1")
    have hp : ContinuousAt (fun z => P (z, Complex.log z)) (-1) := by
      simpa [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment, P] using hc
    have eq := _root_.OSR.Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hp
    have up : Complex.I/2 * (-1:ℂ) * ((Real.pi:ℂ)*Complex.I) = (Real.pi:ℂ)/2 := by
      linear_combination (-((Real.pi:ℂ)/2)) * Complex.I_sq
    have dn : Complex.I/2 * (-1:ℂ) * (-((Real.pi:ℂ)*Complex.I)) = -((Real.pi:ℂ)/2) := by rw [mul_neg, up]
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.sin_pi_div_two, Complex.I_ne_zero] at eq
    apply Complex.I_ne_zero
    linear_combination (-1/4:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment (name : String) : ℂ :=
  if name = "a" then 1 / 2 else (Real.exp Real.pi : ℝ)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ sin(a x log(b x)) log(b x), when a ≠ 0 -/
def rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", .app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 9135
  description := "∫ sin(a x log(b x)) log(b x), when a ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:45" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#45"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: At z = −1 the two limiting logarithms of exp(π) z are π ± iπ. With a = 1/2 the cosine term in the result has opposite nonzero imaginary limits proportional to sinh(π/2). The affine residual vanishes at the witness and cannot cancel the jump. -/
theorem rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .complex := by
  have he : (Real.exp Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos Real.pi).ne'
  apply not_holds_complex_across_log_cut rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate rfl rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment
  · simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate]
  · norm_num [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment, he, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := -Complex.cos ((1/2:ℂ) * p.1 * ((Real.pi:ℂ)+p.2)) * 2 + -((p.1+1)*k "I1")
    have hloc : (fun z => P (z,Complex.log z)) =ᶠ[𝓝 (-1:ℂ)]
        (fun z => eval FieldInterpretation.complex (assignmentWithIntegralValues rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment (rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst)
          (fun h z => (z + 1) * k h) rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.x z) rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.result) := by
      filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
      have logarithm : Complex.log (Complex.exp (Real.pi : ℂ) * z) = (Real.pi : ℂ) + Complex.log z := by
        simpa only [Real.log_exp,Complex.ofReal_exp] using Complex.log_ofReal_mul (Real.exp_pos Real.pi) hz
      norm_num [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.sampleAssignment, P,logarithm]
    have eq := _root_.OSR.Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr_of_eventuallyEq hloc)
    have up : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) =
        -((Real.pi:ℂ)/2+((Real.pi:ℂ)/2)*Complex.I) := by ring
    have dn : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+ -((Real.pi:ℂ)*Complex.I)) =
        -((Real.pi:ℂ)/2-((Real.pi:ℂ)/2)*Complex.I) := by ring
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.cos_add,Complex.cos_sub,Complex.sin_mul_I,Complex.cos_pi_div_two,
      Complex.sin_pi_div_two] at eq
    have hs : Complex.sinh ((Real.pi:ℂ)/2) ≠ 0 := by
      have hs' : Real.sinh (Real.pi/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      exact_mod_cast hs'
    apply mul_ne_zero hs Complex.I_ne_zero
    linear_combination (1/4:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.8 #47** with `a n ≠ 0` and `m = n - 1`, over ℝ: `d/dx (a xⁿ log (b x)) = xⁿ⁻¹ (a n log (b x) + a)`. -/
theorem rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body
    rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "a" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_n, hmn]; ring
    exact_mod_cast this
  subst hkj
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body →
      0 < env "b" * w ∧ (j < 0 → ¬w = 0) := by
    intro w h
    simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
    first | exact ⟨h.2, h.1.2.1⟩ | exact ⟨h.1.2.2, h.1.2.1⟩ | tauto | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn]
    first | exact hw'.1 | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hm1]
    first | exact ⟨⟨⟨h2, h1⟩, hW'⟩, hn0⟩ | exact ⟨⟨h2, h1⟩, hW', hn0⟩ | tauto | (trace_state; sorry)
  · simp only [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hb0, -⟩ := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hb0
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * Real.sin (env "a" * t ^ j * Real.log (env "b" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body = t ^ (j - 1) * Real.sin (env "a" * t ^ j * Real.log (env "b" * t)) * Real.log (env "b" * t) := by
      simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkn]
    set v1 := (env "a" * env "n")⁻¹ with hv1_def
    set ni := (env "n")⁻¹ with hni_def
    have hv : env "a" * env "n" * v1 = 1 := by rw [hv1_def]; exact mul_inv_cancel₀ hW
    have hni : env "n" * ni = 1 := by rw [hni_def]; exact mul_inv_cancel₀ hn0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result) =
        fun w => -1 * Real.cos (env "a" * w ^ j * Real.log (env "b" * w)) * v1 + -1 * 1 * ni * Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hm1, hv1_def, hni_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hb0.ne'
    have hu : HasDerivAt (fun w => (env "a" * w ^ j * Real.log (env "b" * w))) (env "a" * ((j : ℝ) * t ^ (j - 1)) * Real.log (env "b" * t) + env "a" * t ^ j * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul (env "a")).mul hlog
    refine ((((((Real.hasDerivAt_cos _).comp t hu).const_mul (-1)).mul_const v1)).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    generalize (env "a" * t ^ j * Real.log (env "b" * t)) = Uv
    rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel], div_eq_mul_inv]
    have hbt : env "b" * t * (env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
    generalize t ^ (j - 1) = R
    generalize (env "b" * t)⁻¹ = Y at hbt ⊢
    generalize Real.log (env "b" * t) = Lg
    clear_value v1 ni
    simp only [h_n] at hv hni ⊢
    linear_combination (Real.sin Uv * R) * ((Lg + ni) * hv + (env "a" * v1) * hbt - (env "a" * v1) * hni)

/-- **4.7.8 #48** with `a n ≠ 0` and `m = n - 1`, over ℝ: `d/dx (a xⁿ log (b x)) = xⁿ⁻¹ (a n log (b x) + a)`. -/
theorem rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body
    rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "a" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_n, hmn]; ring
    exact_mod_cast this
  subst hkj
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body →
      0 < env "b" * w ∧ (j < 0 → ¬w = 0) := by
    intro w h
    simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
    first | exact ⟨h.2, h.1.2.1⟩ | exact ⟨h.1.2.2, h.1.2.1⟩ | tauto | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn]
    first | exact hw'.1 | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hm1]
    first | exact ⟨⟨⟨h2, h1⟩, hW'⟩, hn0⟩ | exact ⟨⟨h2, h1⟩, hW', hn0⟩ | tauto | (trace_state; sorry)
  · simp only [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hb0, -⟩ := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hb0
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * Real.cos (env "a" * t ^ j * Real.log (env "b" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body = t ^ (j - 1) * Real.cos (env "a" * t ^ j * Real.log (env "b" * t)) * Real.log (env "b" * t) := by
      simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkn]
    set v1 := (env "a" * env "n")⁻¹ with hv1_def
    set ni := (env "n")⁻¹ with hni_def
    have hv : env "a" * env "n" * v1 = 1 := by rw [hv1_def]; exact mul_inv_cancel₀ hW
    have hni : env "n" * ni = 1 := by rw [hni_def]; exact mul_inv_cancel₀ hn0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result) =
        fun w => Real.sin (env "a" * w ^ j * Real.log (env "b" * w)) * v1 + -1 * 1 * ni * Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hm1, hv1_def, hni_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hb0.ne'
    have hu : HasDerivAt (fun w => (env "a" * w ^ j * Real.log (env "b" * w))) (env "a" * ((j : ℝ) * t ^ (j - 1)) * Real.log (env "b" * t) + env "a" * t ^ j * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul (env "a")).mul hlog
    refine (((((Real.hasDerivAt_sin _).comp t hu).mul_const v1)).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    generalize (env "a" * t ^ j * Real.log (env "b" * t)) = Uv
    rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel], div_eq_mul_inv]
    have hbt : env "b" * t * (env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
    generalize t ^ (j - 1) = R
    generalize (env "b" * t)⁻¹ = Y at hbt ⊢
    generalize Real.log (env "b" * t) = Lg
    clear_value v1 ni
    simp only [h_n] at hv hni ⊢
    linear_combination (Real.cos Uv * R) * ((Lg + ni) * hv + (env "a" * v1) * hbt - (env "a" * v1) * hni)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.conditions rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.body rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.result rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.body → 0 < env "b" * w := by
    intro w h
    simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h
    first | exact h.1 | exact h.2 | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real]
    first | exact hD w hw | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hN0]
    first | exact hD w hw | (trace_state; sorry)
  · simp only [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hbt := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbt
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate.result) =
        fun w => -1 * Real.cos (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hbt.ne'
    have hu : HasDerivAt (fun w => env "a" * w * Real.log (env "b" * w))
        (env "a" * 1 * Real.log (env "b" * t) + env "a" * t * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).mul hlog
    have hT := (Real.hasDerivAt_cos _).comp t hu
    refine (((hT.const_mul (-1)).mul_const _).add hΦ.neg).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real]
    have hb0 : env "b" ≠ 0 := by rintro h; simp [h] at hbt
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.conditions rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.body rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.result rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.body → 0 < env "b" * w := by
    intro w h
    simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h
    first | exact h.1 | exact h.2 | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real]
    first | exact hD w hw | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hN0]
    first | exact hD w hw | (trace_state; sorry)
  · simp only [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hbt := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbt
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate.result) =
        fun w => Real.sin (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hbt.ne'
    have hu : HasDerivAt (fun w => env "a" * w * Real.log (env "b" * w))
        (env "a" * 1 * Real.log (env "b" * t) + env "a" * t * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).mul hlog
    have hT := (Real.hasDerivAt_sin _).comp t hu
    refine ((hT.mul_const _).add hΦ.neg).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real]
    have hb0 : env "b" ≠ 0 := by rintro h; simp [h] at hbt
    first | (field_simp; ring) | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #47: rewriting as another integral. -/
theorem rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions
      rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result
      rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (hasDerivAt_fun_comp (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real : rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 4.7.8 #48: rewriting as another integral. -/
theorem rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions
      rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result
      rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (hasDerivAt_fun_comp (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real : rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitution .real :=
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

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_real_integer_exponents : rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate) rfl []
    (by simp [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction, rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate]) (by simp)
    rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction_holds_real : rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction, rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction_holds_real_integer_exponents : rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction, rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction_holds_real : rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction, rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction_holds_real_integer_exponents : rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction, rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_real_integer_exponents : rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate) rfl []
    (by simp [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction, rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate]) (by simp)
    rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents
