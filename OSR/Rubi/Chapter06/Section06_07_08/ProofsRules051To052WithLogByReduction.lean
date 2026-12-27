module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.SampleValues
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

theorem Section06_07_08.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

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

end OSR.Rubi
