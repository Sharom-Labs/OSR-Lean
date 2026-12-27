module

public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment (s : String) : ℂ :=
  if s="a" then (Real.pi : ℂ)*Complex.I else if s ∈ ["e","c"] then 1 else 0

theorem Section06_03_12.hyperbolicCosineOfPiIPlusSquare_one : hyperbolicCosineOfPiIPlusSquare 1 = -((Real.cosh 1 : ℝ):ℂ) := by
  simp [hyperbolicCosineOfPiIPlusSquare,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tanh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .tanh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 11899
  description := "RUBI 6.3.12 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:3" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: At z=1 the log argument cosh(πi+z²) is a negative real, with nonzero complex derivative. The source tanh is defined in a neighbourhood. The explicit principal log term is discontinuous even with a differentiable residual primitive. -/
theorem rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.Holds .complex := by
  have hn : hyperbolicCosineOfPiIPlusSquare 1 ≠ 0 := by rw [Section06_03_12.hyperbolicCosineOfPiIPlusSquare_one]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne')
  have near : ∀ᶠ z in 𝓝 (1:ℂ), hyperbolicCosineOfPiIPlusSquare z≠0 := (show ContinuousAt hyperbolicCosineOfPiIPlusSquare 1 by unfold hyperbolicCosineOfPiIPlusSquare; fun_prop).eventually_ne hn
  have guards : ∀ g ∈ rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment := by
    norm_num [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment]
  have dom : ∀ᶠ z in 𝓝 (1:ℂ), Defined FieldInterpretation.complex (Function.update rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment "x" z) rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.body := by
    filter_upwards [near] with w hw
    simpa [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate,rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment,Defined,eval,FieldInterpretation.complex,hyperbolicCosineOfPiIPlusSquare] using hw
  let H := rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.integrals[0]!.2
  let slope := eval FieldInterpretation.complex (Function.update rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment "x" (1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have slopes : ∀ i ∈ rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.integrals, HasDerivAt (Φ i.1) (eval FieldInterpretation.complex (Function.update rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment "x" (1:ℂ)) i.2) 1 := by
    intro i hi
    simp only [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate] using ((hasDerivAt_id' (1:ℂ)).mul_const slope)
  intro rule
  have hc := (((rule rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment guards 1 dom).2 Φ slopes).2).continuousAt
  have reduced : ContinuousAt (fun z : ℂ => Complex.log (hyperbolicCosineOfPiIPlusSquare z)*2⁻¹) 1 := by
    simpa [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate,rubi06_03_12Rule003LinearTimesTanhOfQuadraticReduction.sharedSampleAssignment,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hyperbolicCosineOfPiIPlusSquare] using hc
  have cont : ContinuousAt (fun z : ℂ => Complex.log (hyperbolicCosineOfPiIPlusSquare z)) 1 := by
    simpa [mul_assoc] using reduced.mul_const (2:ℂ)
  have hs : Complex.sinh ((Real.pi:ℂ)*Complex.I+1) = -((Real.sinh 1 : ℝ):ℂ) := by
    simp [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  have ds := (Complex.hasStrictDerivAt_cosh _).comp (1:ℂ)
    (((hasStrictDerivAt_id (1:ℂ)).pow 2).const_add ((Real.pi:ℂ)*Complex.I))
  have da : HasStrictDerivAt hyperbolicCosineOfPiIPlusSquare (-((Real.sinh 1:ℝ):ℂ)*2) 1 := by
    unfold hyperbolicCosineOfPiIPlusSquare
    simpa [Function.comp_def,hs] using ds
  have nz : -((Real.sinh 1:ℝ):ℂ)*2≠0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr zero_lt_one).ne')) (by norm_num)
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z:=hyperbolicCosineOfPiIPlusSquare 1) (by rw [Section06_03_12.hyperbolicCosineOfPiIPlusSquare_one,Complex.neg_re,Complex.ofReal_re]; exact neg_lt_zero.mpr (Real.cosh_pos 1)) (by rw [Section06_03_12.hyperbolicCosineOfPiIPlusSquare_one,Complex.neg_im,Complex.ofReal_im,neg_zero])
  change Tendsto Complex.log (𝓝 (hyperbolicCosineOfPiIPlusSquare 1)) _
  rw [←da.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 cont

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.conditions rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.body
    rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.result rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Real.cosh_pos,
        hc0] at h ⊢
  · simp only [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate.result) = fun w => env "e" *
            Real.log (Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2)) * (2 * env "c")⁻¹ +
            (2 * env "c" * env "d" - env "b" * env "e") * (2 * env "c")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := ((Real.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c")
      t)).log (Real.cosh_pos _).ne'
    have hch := (Real.cosh_pos (env "a" + env "b" * t + env "c" * t ^ 2)).ne'
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_03_12Rule003LinearTimesTanhOfQuadraticReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    simp only [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring

end

end OSR.Rubi
