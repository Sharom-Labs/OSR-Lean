module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules026To050ByReduction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_01_01.RuleLemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IsolatedCutPoints
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.PiecewiseLinearRoots
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.VariesQuadratic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19359
  description := "RUBI 4.1.1.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  change d≠0 at g1
  let θ := c+d*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g0; linarith
  have sn : S≠0 := pt.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := bTimesCosineOverSqrtOfLinearInSineValue a b θ
  obtain ⟨uu,du⟩ := hasDerivAt_cosine_over_sqrt_linear_in_sine (e:=c) (f:=d) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let H (u : ℝ) := 2*a+ -u^2
  have idH : H U=P := by dsimp only [H, P, linearInSineValue]; linarith
  have hn : H U ≠ 0 := by rw [idH]; exact hp.ne'
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g1,hF,hu,_,du,?_⟩
  change S⁻¹ = -(2*d⁻¹*(H U)⁻¹*(-(d*S/2)))
  rw [idH,← sq]
  field_simp [g1,sn]

theorem rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[2]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[3]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  have sn : S≠0 := pt.1.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := bTimesCosineOverSqrtOfLinearInSineValue a b θ
  obtain ⟨uu,du⟩ := hasDerivAt_cosine_over_sqrt_linear_in_sine (e:=e) (f:=f) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let Q := linearInSineValue c d θ
  have qn : Q≠0 := pt.2
  have bn : b≠0 := by
    intro hz
    apply g0
    change b*c+ -(a*d)=0
    have az : a=0 := by nlinarith [hab]
    simp [hz,az]
  let H (u : ℝ) := b*c+a*d+ -(d*u^2)
  have idH : H U=b*Q := by dsimp only [H,Q,linearInSineValue]; rw [uu]; ring
  have hn : H U≠0 := by rw [idH]; exact mul_ne_zero bn qn
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF.1,hu,_,du,?_⟩
  change P*S⁻¹*Q⁻¹= -(2*b*f⁻¹*(H U)⁻¹*(-(f*S/2)))
  rw [idH,← sq]
  field_simp [g3,sn,bn,qn]

end

section
open OSR OSR.Calculus Filter Topology

def rubi04_01_01_01Rule005SinClosedFormNondegenerate : CalculusRule := {rubi04_01_01_01Rule005SinClosedForm with
  id := rubi04_01_01_01Rule005SinClosedForm.id ++ "Nondegenerate"
  conditions := [] ++ [.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule005SinClosedFormNondegenerate.Holds .real := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.result_defined_iff_d_ne_zero FieldInterpretation.real env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℝ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (du.sin).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.real,read]
  have angle : env "c" + (Real.pi : ℝ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+Real.pi/2 := by ring
  rw [angle,Real.sin_add_pi_div_two]
  convert der using 1
  field_simp [hd]

theorem Section04_01_01_01.rule005_applies_with_nonzero_integrand_real :
    ∃ (env : String → ℝ) (t : ℝ), (∀ c ∈ rubi04_01_01_01Rule005SinClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.real env) ∧
      (∀ᶠ u in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" u) rubi04_01_01_01Rule005SinClosedForm.body) ∧
      eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule005SinClosedForm.body ≠ 0 := by
  let env : String → ℝ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.sin_rule_integrand_defined_everywhere _ _),?_⟩
  · simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,env,Condition.Holds,Defined,eval]
  · simp [rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.real,read,env,← div_eq_mul_inv]

theorem rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule005SinClosedFormNondegenerate.Holds .complex := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.result_defined_iff_d_ne_zero FieldInterpretation.complex env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℂ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (((Complex.hasDerivAt_sin _).comp t du)).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.complex,read]
  have angle : env "c" + (Real.pi : ℂ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+(Real.pi : ℂ)/2 := by ring
  rw [angle,Complex.sin_add_pi_div_two]
  exact der.congr_deriv (by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one])

theorem Section04_01_01_01.rule005_applies_with_nonzero_integrand_complex :
    ∃ (env : String → ℂ) (t : ℂ), (∀ c ∈ rubi04_01_01_01Rule005SinClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex env) ∧
      (∀ᶠ u in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" u) rubi04_01_01_01Rule005SinClosedForm.body) ∧
      eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule005SinClosedForm.body ≠ 0 := by
  let env : String → ℂ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.sin_rule_integrand_defined_everywhere _ _),?_⟩
  · simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,env,Condition.Holds,Defined,eval]
  · simp [rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.complex,read,env,← div_eq_mul_inv]

end

section
open OSR OSR.Calculus

def rubi04_01_01_01Rule003SinPowerReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule003SinPowerReduction with
  id := rubi04_01_01_01Rule003SinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rubi04_01_01_01Rule004SinPowerReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule004SinPowerReduction with
  id := rubi04_01_01_01Rule004SinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule019PowerOfLinearInSinReduction with
  id := rubi04_01_01_01Rule019PowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule026PowerOfLinearInSinReduction with
  id := rubi04_01_01_01Rule026PowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule003SinPowerReduction.conditions[0]! ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule003SinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule003SinPowerReduction.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule003SinPowerReduction.integrals[0]! ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b"^2*(env "n"+(-1))*(env "n")⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule004SinPowerReduction.conditions[0]! ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule004SinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule004SinPowerReduction.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have bn := left_ne_zero_of_mul (point t source.self_of_nhds (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule004SinPowerReduction.integrals[0]! ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+1) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := ((co.mul powU).mul_const ((env "b"*env "d"*(env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+2)*(env "b"^2*(env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      simp only [add_sub_cancel_right] at *
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at rel
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule019PowerOfLinearInSinReduction.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have an : env "a" ≠ 0 := by
    intro h
    have hh := point t source.self_of_nhds (by omega)
    have b : env "b" = 0 := by rw [h] at rel; nlinarith [sq_nonneg (env "b")]
    simp [h,b] at hh
  have kn2 : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule019PowerOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule019PowerOfLinearInSinReduction,rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (env "b")).mul powU).mul_const ((env "a"*env "d"*(2*env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"*(2*env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      have step0 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k-1) (fun _ => nz)
      rw [sub_add_cancel] at step0
      simp only [step2,step1,step0]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule026PowerOfLinearInSinReduction.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => src h
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction,rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule010SinPowerRewriting_holds_real_integer_exponents : rubi04_01_01_01Rule010SinPowerRewriting.Holds .real := by
  show rubi04_01_01_01Rule010SinPowerRewritingCopy.Holds .real
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have low := gs _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions[0]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
  have high := gs _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions[1]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
  norm_num [rubi04_01_01_01Rule010SinPowerRewritingCopy,Condition.Holds,Defined,eval,FieldInterpretation.real] at low high
  rw [en] at low high
  have n0 : n=0 := by
    have l : (-1:ℤ)<n := by exact_mod_cast low
    have h : n<(1:ℤ) := by exact_mod_cast high
    omega
  subst n
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule010SinPowerRewritingCopy,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    change Defined .real (Function.update env "x" v) _
    norm_num [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc]
  · filter_upwards with v
    norm_num [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc]
  · have slope := slopes _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.integrals[0]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.integrals by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
    simpa [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc] using slope

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12806
  description := "RUBI 4.1.1.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#11"

/-- integration.rubi04_01_01_01Rule002SinSquaredClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2"
  shape := .antideriv; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["c", "d"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)]
  priority := 12805
  description := "RUBI 4.1.1.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#2"

/-- integration.rubi04_01_01_01Rule006SinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule006SinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule006SinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12896
  description := "RUBI 4.1.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#6"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule006SinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule006SinClosedFormNondegenerate.conditions rubi04_01_01_01Rule006SinClosedFormNondegenerate.body
    rubi04_01_01_01Rule006SinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule006SinClosedFormNondegenerate.result) =
        fun w => -Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun]
    refine (((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.real]
    field_simp

theorem rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule006SinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule006SinClosedFormNondegenerate.conditions rubi04_01_01_01Rule006SinClosedFormNondegenerate.body
    rubi04_01_01_01Rule006SinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule006SinClosedFormNondegenerate.result) =
        fun w => -Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun]
    refine (((Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.complex]
    field_simp

theorem rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.conditions rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result) =
        fun w => w * 2⁻¹ + -Real.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body =
        Real.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring

theorem rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.conditions rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result) =
        fun w => w * 2⁻¹ + -Complex.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body =
        Complex.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Real.cos (env "c" + env "d" * w) * Real.sin (env "c" + env "d" * w) *
            (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Real.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Real.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

theorem rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Complex.cos (env "c" + env "d" * w) *
            Complex.sin (env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Complex.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Complex.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #3: lowering `n` by 2. -/
theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions
      rubi04_01_01_01Rule003SinPowerReductionNondegenerate.body
      rubi04_01_01_01Rule003SinPowerReductionNondegenerate.result rubi04_01_01_01Rule003SinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule003SinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10 hl1
  grind

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_complex : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #4: raising `n` by 2. -/
theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions
      rubi04_01_01_01Rule004SinPowerReductionNondegenerate.body
      rubi04_01_01_01Rule004SinPowerReductionNondegenerate.result rubi04_01_01_01Rule004SinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule004SinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((hc.mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v)) hb1p.self_of_nhds
    (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hg1 hg2 hg3 hb10 hl1
  grind

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_complex : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #19: raising `n` by 1. -/
theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #26: lowering `n` by 2. -/
theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- #10: at `b = c = -1`, `d = 0`, `n = 1/2` the integrand is `sqrt (sin 1)`, but the integral
  contains the
square root of the negative number `sin (-1)`. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_not_holds_real : ¬rubi04_01_01_01Rule010SinPowerRewriting.HoldsForAllExponents .real := by
  show ¬rubi04_01_01_01Rule010SinPowerRewritingCopy.HoldsForAllExponents .real
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_01_01Rule010SinPowerRewritingCopy.body := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact Or.inl hs1
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, Function.update]
    at hI
  rcases hI with h | ⟨-, k, hk⟩
  · linarith
  · exact Toolkit.real_half_ne_intCast k hk

/-- The same constants over `ℂ`. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_not_holds_complex : ¬rubi04_01_01_01Rule010SinPowerRewriting.HoldsForAllExponents .complex := by
  show ¬rubi04_01_01_01Rule010SinPowerRewritingCopy.HoldsForAllExponents .complex
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_01_01Rule010SinPowerRewritingCopy.body := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact Or.inl (by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact
      Complex.ofReal_mem_slitPlane.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hI
  rcases hI with h | ⟨-, k, hk⟩
  · have e : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h
    linarith [Complex.ofReal_mem_slitPlane.1 h]
  · exact Toolkit.complex_half_ne_intCast k hk

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_01Rule001SinPowerSubstitution.x rubi04_01_01_01Rule001SinPowerSubstitution.conditions rubi04_01_01_01Rule001SinPowerSubstitution.body rubi04_01_01_01Rule001SinPowerSubstitution.result
      rubi04_01_01_01Rule001SinPowerSubstitution.integrals rubi04_01_01_01Rule001SinPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vsin hn (.pow K (.sub_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitution .real :=
  rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitution .complex :=
  rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule016PowerOfLinearInSinReduction.conditions rubi04_01_01_01Rule016PowerOfLinearInSinReduction.body rubi04_01_01_01Rule016PowerOfLinearInSinReduction.result rubi04_01_01_01Rule016PowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule016PowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule016PowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hr1 := L.root_of_half _ _ (k1 + 1) hF (by push_cast; ring)
  have hb1 : (a + b * I.sin (c + d * x)) ^ k1 = (a + b * I.sin (c + d * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin (c + d * x)) ^ k1) k1 hF
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 * (a + b * I.sin
      (c + d * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := hz2
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1)
      (r := I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨hp2.1, ⟨⟨hp2.1, mul_ne_zero (H3) (H4)⟩, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (c + d * x)) ^ k1 * b ^ 2 * I.root (a + b * I.sin
      (c + d * x)) 2 * (2 * (k1 : 𝕜) - 1))) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin
      (c + d * x)) ^ 2)) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub (((a + b * I.sin (c + d * x)) ^ k1 * I.root (a + b * I.sin (c + d * x)) 2 *
      (2 * (k1 : 𝕜) - 1)) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin (c + d * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show 2 * (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) + 1 / 2) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 / 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule016PowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule016PowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_01_01Rule016PowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int
          (-1)))) rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.body)
      rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.result rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 : d * I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := by
    rw [show d * I.root (a + b * I.sin (c + d * x)) 2 = d * I.root (a + b * I.sin
        (c + d * x)) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H5 H4))
  refine ⟨⟨⟨H5, hn1⟩, fun _ => H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b ^ 2) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hs1 := L.root_sq _ H5
  refine eq_of_eq_add_mul_sub ((-1) / I.root (a + b * I.sin (c + d * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := (L.root_ne_zero H5 H4)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_01_01_01Rule015SqrtOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.result rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule017OneOverLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule017OneOverLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : d * (b + a * I.sin (c + d * x)) ≠ 0 := by
    rw [show d * (b + a * I.sin (c + d * x)) = d * (a * I.sin (c + d * x) + b) by ring]
    exact mul_ne_zero (H3) ((fun h => mul_ne_zero H1 hF (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨hn1, ?_⟩
  refine eq_of_eq_add_mul_sub ((a) / (a * I.sin (c + d * x) + b) ^ 2) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / ((a + b * I.sin
      (c + d * x)) * (a * I.sin (c + d * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h => mul_ne_zero H1 hF
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.sin (c + d * x) + b = 0 by linear_combination h)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_complex : rubi04_01_01_01Rule017OneOverLinearInSinClosedForm.HoldsForAllExponents .complex :=
    (rubi04_01_01_01Rule017OneOverLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_01Rule019PowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule019PowerOfLinearInSinReduction, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_01Rule026PowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_complex : rubi04_01_01_01Rule003SinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_real : rubi04_01_01_01Rule003SinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_real_integer_exponents : rubi04_01_01_01Rule003SinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_complex : rubi04_01_01_01Rule004SinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_real : rubi04_01_01_01Rule004SinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_real_integer_exponents : rubi04_01_01_01Rule004SinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule005SinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule005SinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule005SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule005SinClosedForm, rubi04_01_01_01Rule005SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule005SinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule005SinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule005SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule005SinClosedForm, rubi04_01_01_01Rule005SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm, rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm, rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution, rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule002SinSquaredClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm, rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule002SinSquaredClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm, rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule006SinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule006SinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule006SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule006SinClosedForm, rubi04_01_01_01Rule006SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule006SinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule006SinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule006SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule006SinClosedForm, rubi04_01_01_01Rule006SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

private theorem hasDerivAt_arctan_sine_sum {𝕜 : Type} [RCLike 𝕜] {sn cs T : 𝕜 → 𝕜} (hs : ∀ z, HasDerivAt sn (cs z) z)
    (hc : ∀ z, HasDerivAt cs (-sn z) z) (h1 : ∀ z, sn z ^ 2 + cs z ^ 2 = 1) {a b c d s t : 𝕜}
    (hq : s ^ 2 = a ^ 2 - b ^ 2) (s0 : s ≠ 0) (d0 : d ≠ 0) (A0 : a + s ≠ 0)
    (D0 : a + s + b * sn (c + d * t) ≠ 0) (B0 : a + b * sn (c + d * t) ≠ 0)
    (hT : HasDerivAt T (1 + (b * cs (c + d * t) * (a + s + b * sn (c + d * t))⁻¹) ^ 2)⁻¹
      (b * cs (c + d * t) * (a + s + b * sn (c + d * t))⁻¹)) :
    HasDerivAt (fun v => v * s⁻¹ + 2 * (d * s)⁻¹ * T (b * cs (c + d * v) * (a + s + b * sn (c + d * v))⁻¹))
      (a + b * sn (c + d * t))⁻¹ t := by
  have hl : HasDerivAt (fun v : 𝕜 => c + d * v) d t := (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  have hS := (hs (c + d * t)).comp t hl
  have hC := (hc (c + d * t)).comp t hl
  have hw := (hC.const_mul b).mul (((hS.const_mul b).const_add (a + s)).fun_inv D0)
  have hT' := HasDerivAt.comp t (h := fun v => b * cs (c + d * v) * (a + s + b * sn (c + d * v))⁻¹) hT hw
  refine (((hasDerivAt_id' t).mul_const s⁻¹).add (hT'.const_mul (2 * (d * s)⁻¹))).congr_deriv ?_
  have h := h1 (c + d * t)
  simp only [Function.comp_apply]
  generalize sn (c + d * t) = S at *
  generalize cs (c + d * t) = C at *
  have e : 1 + (b * C * (a + s + b * S)⁻¹) ^ 2 = 2 * (a + s) * (a + b * S) * ((a + s + b * S) ^ 2)⁻¹ := by
    field_simp
    linear_combination b ^ 2 * h + hq
  rw [e]
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (s * (a + s) * (a + b * S))) * h - (1 / (s * (a + s) * (a + b * S))) * hq

/-- Instance: `a = 2`, `b = d = 1`, and `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.result
  intro env hcs t _
  have K := PowerDerivativeLaws.real
  have L := InterpretationLaws.real
  simp [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp, ha, b0, d0⟩ := hcs
  change 0 < a ^ 2 + -b ^ 2 at hp
  have hr : FieldInterpretation.real.rootDefined (a ^ 2 + -b ^ 2) 2 := (L.root_of_pos _ (show (0 : ℝ) < a ^ 2 + -b ^ 2 by linarith)).1
  have hsn : 0 ≤ FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 := Real.sqrt_nonneg _
  have hq : FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by linarith
  generalize FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a - s) * h + hq))
  have hsAbs : ∀ v, |b * Real.sin (c + d * v)| < |a| := fun v => by
    have h1 := Real.sin_sq_le_one (c + d * v)
    exact sq_lt_sq.1 (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)])
  have hD : ∀ v, a + s + b * Real.sin (c + d * v) ≠ 0 := fun v => by
    have h2 := hsAbs v
    change 0 < a at ha
    rw [abs_of_pos ha, abs_lt] at h2; exact ne_of_gt (by linarith [h2.1])
  have B0 : a + b * Real.sin (c + d * t) ≠ 0 := fun h => by
    have habs := hsAbs t
    rwa [show b * Real.sin (c + d * t) = -a by linarith, abs_neg, lt_self_iff_false] at habs
  have key := (hasDerivAt_arctan_sine_sum Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq (s := s) (by linear_combination hq) s0 d0 A0 (hD t) B0 ((Real.hasDerivAt_arctan _).congr_deriv (by rw [one_div])))
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · simpa [s0, d0, hD, FieldInterpretation.real] using hr
  · show _ = _
    simp only [FieldInterpretation.real]
    ring

/-- Instance: `a = -2`, `b = d = 1`, and `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.result
  intro env hcs t _
  have K := PowerDerivativeLaws.real
  have L := InterpretationLaws.real
  simp [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp, ha, b0, d0⟩ := hcs
  change 0 < a ^ 2 + -b ^ 2 at hp
  have hr : FieldInterpretation.real.rootDefined (a ^ 2 + -b ^ 2) 2 := (L.root_of_pos _ (show (0 : ℝ) < a ^ 2 + -b ^ 2 by linarith)).1
  have hsn : 0 ≤ FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 := Real.sqrt_nonneg _
  have hq : FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by linarith
  generalize FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + -s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a + s) * h + hq))
  have hsAbs : ∀ v, |b * Real.sin (c + d * v)| < |a| := fun v => by
    have h1 := Real.sin_sq_le_one (c + d * v)
    exact sq_lt_sq.1 (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)])
  have hD : ∀ v, a + -s + b * Real.sin (c + d * v) ≠ 0 := fun v => by
    have h2 := hsAbs v
    change a < 0 at ha
    rw [abs_of_neg ha, abs_lt] at h2; exact ne_of_lt (by linarith [h2.2])
  have B0 : a + b * Real.sin (c + d * t) ≠ 0 := fun h => by
    have habs := hsAbs t
    rwa [show b * Real.sin (c + d * t) = -a by linarith, abs_neg, lt_self_iff_false] at habs
  have key := (hasDerivAt_arctan_sine_sum Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq (s := -s) (by linear_combination hq) (neg_ne_zero.2 s0) d0 A0 (hD t) B0 ((Real.hasDerivAt_arctan _).congr_deriv (by rw [one_div])))
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · simpa [s0, d0, hD, FieldInterpretation.real] using hr
  · show _ = _
    simp only [FieldInterpretation.real]
    ring

set_option maxHeartbeats 900000 in
/-- The argument of that `arctan` varies. -/
private theorem varies_arctan_sine_sum {E : HeadInterpretation ℂ} {a b c d s t : ℂ} (d0 : d ≠ 0) (b0 : b ≠ 0) (A0 : a + s ≠ 0)
    (hD : ∀ᶠ v in 𝓝 t, a + s + b * Complex.sin (c + d * v) ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 + (b * Complex.cos (c + d * v) *
      (a + s + b * Complex.sin (c + d * v))⁻¹) ^ 2 := by
  have L := InterpretationLaws.complexWithHeads E
  have hw : ∀ v : ℂ, a + s + b * Complex.sin (c + d * v) ≠ 0 →
      HasDerivAt (fun v => b * Complex.cos (c + d * v) *
        (a + s + b * Complex.sin (c + d * v))⁻¹)
        (-(d * b) * (b + (a + s) * Complex.sin (c + d * v)) *
          ((a + s + b * Complex.sin (c + d * v)) ^ 2)⁻¹) v := by
    intro v D0
    have hl : HasDerivAt (fun v : ℂ => c + d * v) d v := (((hasDerivAt_id' v).const_mul d).const_add c).congr_deriv (mul_one d)
    have hS := (Complex.hasDerivAt_sin (c + d * v)).comp v hl
    have hC := (Complex.hasDerivAt_cos (c + d * v)).comp v hl
    refine ((hC.const_mul b).mul (((hS.const_mul b).const_add (a + s)).fun_inv D0)).congr_deriv ?_
    have h := Complex.sin_sq_add_cos_sq (c + d * v)
    simp only [Function.comp_apply]
    change a + s + b * Complex.sin (c + d * v) ≠ 0 at D0
    generalize Complex.sin (c + d * v) = S at *
    generalize Complex.cos (c + d * v) = C at *
    linear_combination (norm := (field_simp; ring)) (-(d * b ^ 2) / (a + s + b * S) ^ 2) * h
  refine hasNonzeroDerivativeNear_one_add_sq ⟨fun v => -(d * b) * (b + (a + s) * Complex.sin (c + d * v)) * ((a + s + b * Complex.sin (c + d * v)) ^ 2)⁻¹, ?_⟩ (hD.mono fun v hv => (hw v hv).differentiableAt)
  filter_upwards [nhdsWithin_le_nhds hD, L.fn.eventually_add_mul_sin_linear_ne_zero b c A0 d0 t] with v hv h
  exact ⟨hw v hv, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero d0 b0)) h) (inv_ne_zero (pow_ne_zero 2 hv))⟩
/-- RUBI 4.1.1.1 #30, off the branch cuts of the arctangent -/
def rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts : CalculusRule := { rubi04_01_01_01Rule027OneOverLinearInSinClosedForm with
  id := "integration.rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2)))]
  description := "RUBI 4.1.1.1 #30, off the branch cuts of the arctangent" }

noncomputable def rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
    env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v)) (fun env hc t _ => ?_) fun env hc t h0 hF e he => ?_
  · simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc
    slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm] at hc
    exact L.fn.eventually_add_mul_sin_linear_ne_zero _ _ (by tauto) (by tauto) t
  simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc hF
  slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm] at hc hF
  simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by tauto
  have b0 : env "b" ≠ 0 := by tauto
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "a" ^ 2 + -1 * env "b" ^ 2) 2 := by
    have hp : 0 < (env "a" ^ 2 + -1 * env "b" ^ 2).re := by
      have := hc.1
      simp_all [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    exact ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq := L.root_sq _ hr
  have A0 : env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 ≠ 0 := by
    intro hh
    apply b0
    suffices h : (env "b") ^ 2 = 0 from (pow_eq_zero_iff two_ne_zero).1 h
    linear_combination (env "a" - ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2)) * hh + hq
  have hD : ∀ᶠ v in 𝓝 t, env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
      env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v) ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ h0
    change ContinuousAt (fun v : ℂ => _ + env "b" * Complex.sin (env "c" + env "d" * v)) t
    fun_prop
  exact ⟨hD.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts]
      simp_all,
    (varies_arctan_sine_sum (E := E) (s := (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2) d0 b0 A0 hD).congr
      fun v => by slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts]; simp only [neg_mul, one_mul]; rfl⟩

set_option maxHeartbeats 600000 in
/-- Instance: `a = 2`, `b = d = 1`, `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_01Rule027OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp', -, b0, d0⟩ := hcs
  have hp : 0 < (a ^ 2 + -b ^ 2).re := by
    simp only [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.zero_re] at hp'
    exact hp'.2.2
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a ^ 2 + -b ^ 2) 2 := ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq : (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by simp [h] at hp
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a - s) * h + hq))
  have hC1 : ∀ᶠ v in 𝓝 t, a + s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v) ≠ 0 ∧
      1 + (b * (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v) * (a + s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1.2, hC.2] with v h1 h2
    exact ⟨h1.elim id (L.pow.ne_zero _ _), by simpa using h2⟩
  have hD0 := hC1.mono fun v h => h.1
  have B0 : a + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := by
    exact hF.self_of_nhds.elim id (L.pow.ne_zero _ _)
  let z := b * Complex.cos (c + d * t) * (a + s + b * Complex.sin (c + d * t))⁻¹
  have hZ : 1 + 1 * z ^ 2 ∈ Complex.slitPlane := by
    rw [one_mul]
    exact hC1.self_of_nhds.2
  have D := (arctanDefined_and_hasDerivAt_complex E hZ).2
  rw [one_mul] at D
  have key := (hasDerivAt_arctan_sine_sum L.fn.sin L.fn.cos L.fn.sq (s := s) (by linear_combination hq) s0 d0 A0 hD0.self_of_nhds B0 D)
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · refine ⟨⟨hr, .inl s0⟩, ⟨hr, .inl ⟨d0, s0⟩⟩, ⟨hr, hC1.mono fun _ hv => .inl hv.1⟩, ?_⟩
    exact hC1.mono fun _ hv => hv.2
  · show _ = _
    simp only [mul_inv, inv_neg, mul_neg, neg_mul, mul_comm s⁻¹ d⁻¹]
/-- RUBI 4.1.1.1 #31, off the branch cuts of the arctangent -/
def rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts : CalculusRule := { rubi04_01_01_01Rule028OneOverLinearInSinClosedForm with
  id := "integration.rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2)))]
  description := "RUBI 4.1.1.1 #31, off the branch cuts of the arctangent" }

noncomputable def rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
    env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v)) (fun env hc t _ => ?_) fun env hc t h0 hF e he => ?_
  · simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc
    slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm] at hc
    exact L.fn.eventually_add_mul_sin_linear_ne_zero _ _ (by tauto) (by tauto) t
  simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc hF
  slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm] at hc hF
  simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by tauto
  have b0 : env "b" ≠ 0 := by tauto
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "a" ^ 2 + -1 * env "b" ^ 2) 2 := by
    have hp : 0 < (env "a" ^ 2 + -1 * env "b" ^ 2).re := by
      have := hc.1
      simp_all [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    exact ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq := L.root_sq _ hr
  have A0 : env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 ≠ 0 := by
    intro hh
    apply b0
    suffices h : (env "b") ^ 2 = 0 from (pow_eq_zero_iff two_ne_zero).1 h
    linear_combination (env "a" - (-(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2)) * hh + hq
  have hD : ∀ᶠ v in 𝓝 t, env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
      env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v) ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ h0
    change ContinuousAt (fun v : ℂ => _ + env "b" * Complex.sin (env "c" + env "d" * v)) t
    fun_prop
  exact ⟨hD.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts]
      simp_all,
    (varies_arctan_sine_sum (E := E) (s := -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2) d0 b0 A0 hD).congr
      fun v => by slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts]; simp only [neg_mul, one_mul]; rfl⟩

set_option maxHeartbeats 600000 in
/-- Instance: `a = −2`, `b = d = 1`, `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_01Rule028OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp', -, b0, d0⟩ := hcs
  have hp : 0 < (a ^ 2 + -b ^ 2).re := by
    simp only [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.zero_re] at hp'
    exact hp'.2.2
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a ^ 2 + -b ^ 2) 2 := ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq : (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by simp [h] at hp
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + -s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a + s) * h + hq))
  have hC1 : ∀ᶠ v in 𝓝 t, a + -s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v) ≠ 0 ∧
      1 + (b * (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v) * (a + -s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1.2, hC.2] with v h1 h2
    exact ⟨h1.elim id (L.pow.ne_zero _ _), by simpa using h2⟩
  have hD0 := hC1.mono fun v h => h.1
  have B0 : a + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := by
    exact hF.self_of_nhds.elim id (L.pow.ne_zero _ _)
  let z := b * Complex.cos (c + d * t) * (a + -s + b * Complex.sin (c + d * t))⁻¹
  have hZ : 1 + 1 * z ^ 2 ∈ Complex.slitPlane := by
    rw [one_mul]
    exact hC1.self_of_nhds.2
  have D := (arctanDefined_and_hasDerivAt_complex E hZ).2
  rw [one_mul] at D
  have key := (hasDerivAt_arctan_sine_sum L.fn.sin L.fn.cos L.fn.sq (s := -s) (by linear_combination hq) (neg_ne_zero.2 s0) d0 A0 hD0.self_of_nhds B0 D)
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · refine ⟨⟨hr, .inl s0⟩, ⟨hr, .inl ⟨d0, s0⟩⟩, ⟨hr, hC1.mono fun _ hv => .inl hv.1⟩, ?_⟩
    exact hC1.mono fun _ hv => hv.2
  · show _ = _
    simp only [mul_inv, inv_neg, mul_neg, neg_mul, mul_comm s⁻¹ d⁻¹]

end OSR.Rubi
