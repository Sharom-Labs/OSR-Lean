module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.MiscellaneousTrigonometric
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem Section04_07_09.rule081_residual_undefined_in_source_domain_real (env : String → ℝ)
    (guards : ∀ g ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions, g.Holds FieldInterpretation.real env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.body) ∧
      ¬ Defined FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.integrals[0]!.2 := by
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ge := guards _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions[0]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond])
  have gn := guards _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions[1]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond])
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.real,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℝ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℝ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℝ => env "c" * Real.cos (env "a"*v) + env "d"*v*Real.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Real.cos (env "a"*t) + env "d"*t*Real.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Defined,eval,FieldInterpretation.real,i2,im] using hv
  · norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Defined,eval,FieldInterpretation.real,i2,im,atp]

/-- `rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate`, stated through its shared definition. -/
def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate : CalculusRule := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond

/-- counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. -/
theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate.Holds .real := by
  show ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.Holds .real
  let env : String → ℝ := fun _ => 1
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have guards : ∀ g ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions, g.Holds FieldInterpretation.real env := by
    norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2]
  obtain ⟨t, source, bad⟩ := Section04_07_09.rule081_residual_undefined_in_source_domain_real env guards
  apply not_reductionHolds_of_residual_integrand_undefined env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem Section04_07_09.rule081_residual_undefined_in_source_domain_complex (env : String → ℂ)
    (guards : ∀ g ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions, g.Holds FieldInterpretation.complex env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.body) ∧
      ¬ Defined FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.integrals[0]!.2 := by
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ge := guards _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions[0]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond])
  have gn := guards _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions[1]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond])
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.complex,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℂ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℂ => env "c" * Complex.cos (env "a"*v) + env "d"*v*Complex.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Complex.cos (env "a"*t) + env "d"*t*Complex.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Defined,eval,FieldInterpretation.complex,i2,im] using hv
  · norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Defined,eval,FieldInterpretation.complex,i2,im,atp]

/-- counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. -/
theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate.Holds .complex := by
  show ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.Holds .complex
  let env : String → ℂ := fun _ => 1
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have guards : ∀ g ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCopySecond,Condition.Holds,Defined,eval,FieldInterpretation.complex,env,i2]
  obtain ⟨t, source, bad⟩ := Section04_07_09.rule081_residual_undefined_in_source_domain_complex env guards
  apply not_reductionHolds_of_residual_integrand_undefined env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate` used for other variants. -/
def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1))))
  integrals := []
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.pow (.var "d") (.int 2)) (.int 0)]
  priority := 4100
  description := "RUBI 4.7.9 #79"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#79"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open OSR.Toolkit

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.body rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.result
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h0 := hc _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate])
  have h1 := hc _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate])
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, i2, im, im2]
  have circle := Real.sin_sq_add_cos_sq (env "a"*t)
  generalize Real.sin (env "a"*t) = S at *
  generalize Real.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate_holds_complex_integer_exponents : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.body rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.result
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h0 := hc _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate])
  have h1 := hc _ (show rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.conditions by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate])
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Condition.Holds, Defined, eval, FieldInterpretation.complex, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.complex, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.complex, FieldInterpretation.complex, i2, im, im2]
  have circle := Complex.sin_sq_add_cos_sq (env "a"*t)
  generalize Complex.sin (env "a"*t) = S at *
  generalize Complex.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerate` (the recurrence is replaced by a closed form: the rule shape becomes antideriv and the residual integral is removed). -/
def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected : CalculusRule := { rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected"
  provenance := { rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_real_integer_exponents : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.Holds .real := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_complex_integer_exponents : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.Holds .complex := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate_holds_complex_integer_exponents

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = c = 1, d = -1 and the other metavariables 0 the conditions hold and the integrand x²/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/sin²(x) is not defined at x = π (Lean theorems rubi479r78_counterexample_real and rubi479r78_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction_not_holds_real_integer_exponents : ¬ rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.integrals
  have hg : ∀ᶠ w in 𝓝 (Real.pi), Real.sin w + -1 * w * Real.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => Real.sin w + -1 * w * Real.cos w) (Real.pi) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Real.sin_pi, Real.cos_pi]
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" ∨ s = "c" then 1 else if s = "d" then -1 else 0) (Real.pi) ?_ ?_ ⟨rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.integrals[0]!, by simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction], ?_⟩
  · simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [hg] with w hw
    simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Real.sin_pi]

/-- counterexample: at a = c = 1, d = -1 and the other metavariables 0 the conditions hold and the integrand x²/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/sin²(x) is not defined at x = π (Lean theorems rubi479r78_counterexample_real and rubi479r78_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" ∨ s = "c" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.integrals[0]!, by simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction], ?_⟩
  · simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [hg] with w hw
    simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Complex.sin_pi]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


private theorem lift_corrected (K : PowerDerivativeLaws I P) (h : AntiderivativeHoldsUnderConditions I "x"
    rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.conditions rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.body rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.result) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.conditions rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.body rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.result := by
  let q := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected
  have b (ρ : String → 𝕜) := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ
    (e := q.body) (by decide)
  have g (ρ : String → 𝕜) := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K ρ
    (e := q.result) (by decide)
  intro env hc t hF
  have hs : ∀ c ∈ q.conditions, c.Holds I env := by
    intro c hm
    have hh := hc c hm
    simp only [q, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simpa [ConditionHoldsWithPowers, Condition.Holds, evalWithPowers, DefinedWithPowers, eval, Defined,
        K.pow_two, (I.toInt?_eq _ _).2 (show (2 : 𝕜) = ((2 : ℤ) : 𝕜) by norm_num)] using hh
  have hh := h env hs t (hF.mono fun v hv => (b _).2.1.mp hv)
  exact ⟨hh.1.mono (fun v hv => (g _).2.1.mpr hv), by
    rw [(b _).1.1]
    exact hh.2.congr_of_eventuallyEq (.of_forall fun v => (g _).1.1)⟩


theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_real : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  lift_corrected PowerDerivativeLaws.real rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_real_integer_exponents

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_complex : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lift_corrected PowerDerivativeLaws.complex rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected_holds_complex_integer_exponents)

end

end OSR.Rubi
