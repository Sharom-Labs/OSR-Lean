module

public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombinationFunctions
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section06_07_08.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem Section06_07_08.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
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
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_08.sinh_half_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 11960
  description := "RUBI 6.7.8 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#47"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- complex: counterexample at x=-1 with a=-1/2, b=exp(1), other parameters 0. The source conditions hold and the integrand is defined near x=-1. Discontinuity of the primitive across the negative-real logarithm cut (Lean theorem OSR.SourceCoshCut.rubi678r47Nondeg_refuted_complex). -/
theorem rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then -(2:ℂ)⁻¹ else if s = "b" then (Real.exp 1 : ℝ) else 0
  let H := rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.integrals[0]!.2
  let slope := eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z ≠ 0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env "x" z) rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [near] with z hz
    norm_num [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.complex, env,hz,he]
  have slopes : ∀ i ∈ rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const slope)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.cosh (-(2:ℂ)⁻¹*p.1*(1+p.2))*(-2) - p.1*slope
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.result) =ᶠ[𝓝 (-1:ℂ)]
      fun w => P (w, Complex.log w) := by
    filter_upwards [near] with w hw
    have mulLog : Complex.log (Complex.exp 1 * w) = 1 + Complex.log w := by
      simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    simp [P,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate,eval,assignmentWithIntegralValues,Φ,FieldInterpretation.complex,env,im,mulLog,sub_eq_add_neg]
  have hcP := hc.congr rep
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hcP
  dsimp [P] at eq
  simp only [neg_mul,neg_neg,mul_add,mul_one,mul_neg,Complex.cosh_add,
    Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,Section06_07_08.sinh_half_pi_mul_I,mul_zero,zero_add,mul_neg] at eq
  have nonzero : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero nonzero Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment (env : String → ℂ) (s : String) : ℂ :=
  if s = "n" then 1 else if s = "m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0)]
  priority := 11976
  description := "RUBI 6.7.8 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#49"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .complex := by
  intro bigger
  apply rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex] at ha
  have cg : ∀ g ∈ rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) := by
    normalise [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) "x" z) rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [source] with z hz
    normalise [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] at hz ⊢
    exact hz
  have h := bigger (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) cg t dom
  simpa [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] using h

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_08.sinh_two_inv_mul_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 11967
  description := "RUBI 6.7.8 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#48"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- complex: counterexample at x=-1 with a=1/2, b=1, other parameters 0. The source conditions hold and the integrand is defined near x=-1. The output has unequal limits on the two lips of the principal logarithm cut. The residual slope at the witness is cosh(-i*pi/2) = 0 (Lean theorem OSR.SourceHyperbolicCut.rubi678r48Nondeg_refuted_complex). -/
theorem rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then (2:ℂ)⁻¹ else if s = "b" then 1 else 0
  let Φ (_ : String) (_ : ℂ) : ℂ := 0
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env "x" z) rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))] with z hz
    norm_num [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.complex, env,hz]
  have slopes : ∀ i ∈ rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_singleton] at hi
    subst i
    simpa [eval, FieldInterpretation.complex, env, Φ, Complex.log_neg_one, neg_mul, Toolkit.complex_cosh_half_pi_mul_I] using (hasDerivAt_const (-1:ℂ) (0:ℂ))
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sinh ((2:ℂ)⁻¹*p.1*p.2)*2
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, eval, assignmentWithIntegralValues, Φ, FieldInterpretation.complex, env,im]
  change ContinuousAt (fun w : ℂ => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map Prod.fst) Φ "x" w) rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [neg_mul, mul_neg, neg_neg, mul_one, Complex.sinh_neg, Section06_07_08.sinh_two_inv_mul_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0)]
  priority := 11985
  description := "RUBI 6.7.8 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#50"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .complex := by
  intro bigger
  apply rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex] at ha
  have cg : ∀ g ∈ rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) := by
    normalise [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) "x" z) rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [source] with z hz
    normalise [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] at hz ⊢
    exact hz
  have h := bigger (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) cg t dom
  simpa [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] using h

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.conditions rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.body
    rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.result rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.body →
      0 < env "b" * w := by
    intro w h
    simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate.result) =
            fun w => Real.cosh (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w :=
            by
      funext w
      simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hL := ((hasDerivAt_id' t).const_mul (env "b")).log h0.ne'
    have hG := ((hasDerivAt_id' t).const_mul (env "a")).mul hL
    have hX := (Real.hasDerivAt_cosh _).comp t hG
    refine ((hX.mul_const _).add hΦ1.neg).congr_deriv ?_
    simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hb : env "b" ≠ 0 := (mul_ne_zero_iff.mp h0.ne').1
    have ht : t ≠ 0 := (mul_ne_zero_iff.mp h0.ne').2
    field_simp
    ring

theorem rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.conditions rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.body
    rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.result rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.body →
      0 < env "b" * w := by
    intro w h
    simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate.result) =
            fun w => Real.sinh (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w :=
            by
      funext w
      simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hL := ((hasDerivAt_id' t).const_mul (env "b")).log h0.ne'
    have hG := ((hasDerivAt_id' t).const_mul (env "a")).mul hL
    have hX := (Real.hasDerivAt_sinh _).comp t hG
    refine ((hX.mul_const _).add hΦ1.neg).congr_deriv ?_
    simp [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReductionNondegenerate, eval, FieldInterpretation.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hb : env "b" ≠ 0 := (mul_ne_zero_iff.mp h0.ne').1
    have ht : t ≠ 0 := (mul_ne_zero_iff.mp h0.ne').2
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hzm : (km : ℝ) = (kn : ℝ) - 1 := by
    have h := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, (FieldInterpretation.real.toInt?_eq _ _).1 hkm, (FieldInterpretation.real.toInt?_eq _
        _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  have h0 := hF.self_of_nhds
  simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hem, hen, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, Defined, eval, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto
  · simp [DerivativeLaws.real, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    have hz0 : t ≠ 0 ∨ 0 ≤ kn + -1 := by
      rcases lt_or_ge (kn + -1) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show t ^ (kn) = t ^ (kn + -1) * t ^ 1 from by
      have := zpow_add_natCast_of_division_ring (t) (kn + -1) 1 hz0
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize t ^ (kn + -1) = P0
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hzm : (km : ℝ) = (kn : ℝ) - 1 := by
    have h := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, (FieldInterpretation.real.toInt?_eq _ _).1 hkm, (FieldInterpretation.real.toInt?_eq _
        _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  have h0 := hF.self_of_nhds
  simp [dln, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hem, hen, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, Defined, eval, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto
  · simp [DerivativeLaws.real, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    have hz0 : t ≠ 0 ∨ 0 ≤ kn + -1 := by
      rcases lt_or_ge (kn + -1) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show t ^ (kn) = t ^ (kn + -1) * t ^ 1 from by
      have := zpow_add_natCast_of_division_ring (t) (kn + -1) 1 hz0
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize t ^ (kn + -1) = P0
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #49: rewriting as another integral. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions
      rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result
      rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (hasDerivAt_fun_comp (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn UnaryOperation.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real : rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #50: rewriting as another integral. -/
theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions
      rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result
      rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (hasDerivAt_fun_comp (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn UnaryOperation.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real : rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.result rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.result rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨h0, p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

/-- RUBI 6.7.8 #28, with p ∈ ℤ. -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206870
  description := "RUBI 6.7.8 #28"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#28"

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.conditions rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.body rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.result rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, k, rfl⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_real : rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.HoldsForAllExponents .real := rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws LogarithmLaws.real

/-- RUBI 6.7.8 #32, with p ∈ ℤ. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206874
  description := "RUBI 6.7.8 #32"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32"

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.body rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.result rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, -, -, k, rfl⟩ := hc
  obtain ⟨he, ⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨he, p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_real : rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.HoldsForAllExponents .real := rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws LogarithmLaws.real

end

end OSR.Rubi
