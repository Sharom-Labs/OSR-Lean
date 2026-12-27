module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19690
  description := "RUBI 6.7.9 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#51"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (_root_.OSR.Toolkit.leftFactorOrSelf rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g0
  have g1 := hc _ (show rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g1
  have g2 := hc _ (show rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g2
  have g3 := hc _ (show rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sinh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19626
  description := "RUBI 6.7.9 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#52"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (_root_.OSR.Toolkit.leftFactorOrSelf rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g0
  have g1 := hc _ (show rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g1
  have g2 := hc _ (show rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g2
  have g3 := hc _ (show rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cosh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Section06_07_09.weightedRecurrenceStep_ruleSinhTimesCoshPowersToSinhDoubleAngle (I : FieldInterpretation K)
    (angle : ∀ a, I.fn .sinh (2*a)=2*I.fn .sinh a*I.fn .cosh a)
    (ok : ∀ a, I.fnDefined .sinh a) :
    WeightedRecurrenceStep I ruleSinhTimesCoshPowersToSinhDoubleAngle.conditions ruleSinhTimesCoshPowersToSinhDoubleAngle.body ruleSinhTimesCoshPowersToSinhDoubleAngle.integrals[0].2 reciprocalOfTwoPowerP := by
  intro env guards z weight src
  have eq := guards conditionWEqualsV (by simp [ruleSinhTimesCoshPowersToSinhDoubleAngle,derivedRuleFromRubiFile])
  simp [Condition.Holds,Defined,eval] at eq
  have hp := guards (.int (variableExpression "p")) (by simp [ruleSinhTimesCoshPowersToSinhDoubleAngle,derivedRuleFromRubiFile])
  simp [Condition.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [ruleSinhTimesCoshPowersToSinhDoubleAngle,derivedRuleFromRubiFile,Defined,eval,assignmentWithUAndX,h,eq,ok] at src
  obtain ⟨dn,de⟩ := zpow_mul_zpow_eq_double_angle_zpow _ _ _ n (angle (env "v")) src.1 src.2.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.fn .sinh (env "v"))^n*(I.fn .cosh (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.fn .sinh (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [ruleSinhTimesCoshPowersToSinhDoubleAngle,derivedRuleFromRubiFile,Defined,eval,assignmentWithUAndX,h,eq,ok,im,nz] using And.intro dn fact

/-- `rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting`, stated through its shared definition. -/
def rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting : CalculusRule := { ruleSinhTimesCoshPowersToSinhDoubleAngle with id := "integration.rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting" }

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_real_integer_exponents : rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.Holds .real := by
  show ruleSinhTimesCoshPowersToSinhDoubleAngle.Holds .real
  exact scaled_rewriting_holds_of_weighted_recurrence (by decide)
    (Section06_07_09.weightedRecurrenceStep_ruleSinhTimesCoshPowersToSinhDoubleAngle .real (fun a => Real.sinh_two_mul a) (fun _ => trivial))

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting_holds_complex_integer_exponents : rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting.Holds .complex := by
  show ruleSinhTimesCoshPowersToSinhDoubleAngle.Holds .complex
  exact scaled_rewriting_holds_of_weighted_recurrence (by decide)
    (Section06_07_09.weightedRecurrenceStep_ruleSinhTimesCoshPowersToSinhDoubleAngle .complex (fun a => Complex.sinh_two_mul a) (fun _ => trivial))

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

theorem Section06_07_09.weightedRecurrenceStep_ruleProductOfSinhPowersToDoubleAngle (I : FieldInterpretation K) : WeightedRecurrenceStep I ruleProductOfSinhPowersToDoubleAngle.conditions ruleProductOfSinhPowersToDoubleAngle.body ruleProductOfSinhPowersToDoubleAngle.integrals[0].2 (.int 1) :=
  weightedRecurrenceStep_hyperbolic_double_angle I hyperbolicSineExpression (I.fn .sinh) (I.fnDefined .sinh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

theorem Section06_07_09.weightedRecurrenceStep_ruleProductOfCoshPowersToDoubleAngle (I : FieldInterpretation K) : WeightedRecurrenceStep I ruleProductOfCoshPowersToDoubleAngle.conditions ruleProductOfCoshPowersToDoubleAngle.body ruleProductOfCoshPowersToDoubleAngle.integrals[0].2 (.int 1) :=
  weightedRecurrenceStep_hyperbolic_double_angle I hyperbolicCosineExpression (I.fn .cosh) (I.fnDefined .cosh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

/-- `rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting`, stated through its shared definition. -/
def rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting : CalculusRule := { ruleProductOfSinhPowersToDoubleAngle with id := "integration.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting" }

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting_holds_real_integer_exponents : rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting.Holds .real := by
  show ruleProductOfSinhPowersToDoubleAngle.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleProductOfSinhPowersToDoubleAngle _)

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting_holds_complex_integer_exponents : rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting.Holds .complex := by
  show ruleProductOfSinhPowersToDoubleAngle.Holds .complex
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleProductOfSinhPowersToDoubleAngle _)

/-- `rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting`, stated through its shared definition. -/
def rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting : CalculusRule := { ruleProductOfCoshPowersToDoubleAngle with id := "integration.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting" }

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting_holds_real_integer_exponents : rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting.Holds .real := by
  show ruleProductOfCoshPowersToDoubleAngle.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleProductOfCoshPowersToDoubleAngle _)

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting_holds_complex_integer_exponents : rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting.Holds .complex := by
  show ruleProductOfCoshPowersToDoubleAngle.Holds .complex
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleProductOfCoshPowersToDoubleAngle _)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section06_07_09.two_a_sub_b_add_cosh_double_eq_sinh_sq (a b z : ℝ) : (2*a+ -b)+b*Real.cosh (2*z) = 2*(a+b*(Real.sinh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination b*(Real.cosh_sq_sub_sinh_sq z)

theorem Section06_07_09.two_a_add_b_add_cosh_double_eq_cosh_sq (a b z : ℝ) : (2*a+b)+b*Real.cosh (2*z) = 2*(a+b*(Real.cosh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination -b*(Real.cosh_sq_sub_sinh_sq z)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_real_integer_exponents : rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.conditions rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.body rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.result rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hS : ∀ w : ℝ, Real.sinh (2 * env "c" + 2 * env "d" * w) * 2⁻¹ = Real.sinh (env "c" + env "d" * w) * Real.cosh (env "c" + env "d" * w) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Real.sinh_two_mul]
    ring
  have hS' : ∀ w : ℝ, Real.sinh (2 * env "c" + 2 * env "d" * w) = 2 * (Real.sinh (env "c" + env "d" * w) * Real.cosh (env "c" + env "d" * w)) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Real.sinh_two_mul]
    ring
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, hS, hS'] at hw ⊢
    first | tauto | (simp_all; done) | (field_simp at hw ⊢; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, hS, hS']
    first | done | (left; ring1) | (left; congr 2; ring)

theorem rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_complex_integer_exponents : rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.conditions rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.body rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.result rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hS : ∀ w : ℂ, Complex.sinh (2 * env "c" + 2 * env "d" * w) * 2⁻¹ = Complex.sinh (env "c" + env "d" * w) * Complex.cosh (env "c" + env "d" * w) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Complex.sinh_two_mul]
    ring
  have hS' : ∀ w : ℂ, Complex.sinh (2 * env "c" + 2 * env "d" * w) = 2 * (Complex.sinh (env "c" + env "d" * w) * Complex.cosh (env "c" + env "d" * w)) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Complex.sinh_two_mul]
    ring
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n, hS, hS'] at hw ⊢
    first | tauto | (simp_all; done) | (field_simp at hw ⊢; tauto)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, eval, FieldInterpretation.complex, i2, im1, hk_m, hk_n, hS, hS']
    first | done | (left; ring1) | (left; congr 2; ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting_holds_real_integer_exponents : rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.conditions rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.body rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.result rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hc2 : ∀ w : ℝ, Real.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Real.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    generalize Real.sinh (env "d" + env "e" * w) = S at *
    generalize Real.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1, ?_⟩
    intro hN; apply hw.2; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    try tauto
  · simp only [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sech, Real.tanh_eq_sinh_div_cosh] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    have hN : 2 * env "a" + env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
    field_simp
    linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr

theorem rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting_holds_complex_integer_exponents : rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.conditions rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.body rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.result rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_m] at h
  have hc2 : ∀ w : ℂ, Complex.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Complex.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Complex.cosh_two_mul]
    linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hc2] at hw ⊢
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    generalize Complex.sinh (env "d" + env "e" * w) = S at *
    generalize Complex.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1, ?_⟩
    intro hN; apply hw.2; linear_combination (1 / 2 : ℂ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_m, hc2] at hw ⊢
    try tauto
  · simp only [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_m, hc2] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    have hN : 2 * env "a" + env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX; linear_combination (1 / 2 : ℂ) * hN - env "c" * hr
    field_simp
    linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #70: rewriting as another integral. -/
theorem rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.conditions
      rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.body rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.result
      rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.integrals := by
  intro env _ t hF
  simp [rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : a + b * I.fn UnaryOperation.sinh (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.fn UnaryOperation.sinh
    (c + d * x) * I.fn UnaryOperation.cosh (c + d * x) := by
    rw [(fc.cosh_two_mul_and_sinh_two_mul (2 * c + 2 * d * x) (c + d * x) (by ring)).2]
    field_simp
  simp only [hr1] at hF ⊢
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (2 * c + 2 * d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.sinh (c + d * t) * I.fn UnaryOperation.cosh (c + d * t)) n = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * sh1 * ch1 = z4 at *
  field_simp

theorem rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_real : rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.HoldsForAllExponents .real :=
  rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_complex : rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule072LinearPowerTimesPowerOfLinearInProductOfSinhAndCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.9 #55: rewriting as another integral. -/
theorem Section06_07_09.ruleProductOfSinhPowersToDoubleAngle_holdsOffAllCuts (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" Toolkit.ruleProductOfSinhPowersToDoubleAngle.conditions
      Toolkit.ruleProductOfSinhPowersToDoubleAngle.body Toolkit.ruleProductOfSinhPowersToDoubleAngle.result
      Toolkit.ruleProductOfSinhPowersToDoubleAngle.integrals := by
  intro env hcs t hF
  simp [Toolkit.ruleProductOfSinhPowersToDoubleAngle, Toolkit.derivedRuleFromRubiFile, Toolkit.uTimesPowerOfHyperbolicOfDoubleAngle,
    Toolkit.uTimesProductOfHyperbolicPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn UnaryOperation.sinh w) (p + q) := by
    have h := hb2
    exact (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined UnaryOperation.sinh w := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn UnaryOperation.sinh w) (p + q) = P.pow (I.fn UnaryOperation.sinh w) p * P.pow (I.fn UnaryOperation.sinh w)
    q := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn UnaryOperation.sinh w) (p + q) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh w) p = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn UnaryOperation.sinh w = sh1 at *
  generalize I.fn UnaryOperation.cosh w = ch1 at *
  field_simp

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting_holds_real : rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show Toolkit.ruleProductOfSinhPowersToDoubleAngle.HoldsOffAllCuts .real
  exact Section06_07_09.ruleProductOfSinhPowersToDoubleAngle_holdsOffAllCuts FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting_holds_off_all_cuts : rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting.HoldsOffAllCuts .complex := by
  show Toolkit.ruleProductOfSinhPowersToDoubleAngle.HoldsOffAllCuts .complex
  exact Section06_07_09.ruleProductOfSinhPowersToDoubleAngle_holdsOffAllCuts FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

open OSR.Calculus in
/-- `rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting.withConstantsOffCut with id := "integration.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut" }

/-- The heads of `rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut`. -/
noncomputable def rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewriting_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 6.7.9 #56: rewriting as another integral. -/
theorem Section06_07_09.ruleProductOfCoshPowersToDoubleAngle_holdsOffAllCuts (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" Toolkit.ruleProductOfCoshPowersToDoubleAngle.conditions
      Toolkit.ruleProductOfCoshPowersToDoubleAngle.body Toolkit.ruleProductOfCoshPowersToDoubleAngle.result
      Toolkit.ruleProductOfCoshPowersToDoubleAngle.integrals := by
  intro env hcs t hF
  simp [Toolkit.ruleProductOfCoshPowersToDoubleAngle, Toolkit.derivedRuleFromRubiFile, Toolkit.uTimesPowerOfHyperbolicOfDoubleAngle,
    Toolkit.uTimesProductOfHyperbolicPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn UnaryOperation.cosh w) (p + q) := by
    have h := hb2
    exact (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined UnaryOperation.cosh w := fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn UnaryOperation.cosh w) (p + q) = P.pow (I.fn UnaryOperation.cosh w) p * P.pow (I.fn UnaryOperation.cosh w)
    q := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn UnaryOperation.cosh w) (p + q) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh w) p = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn UnaryOperation.sinh w = sh1 at *
  generalize I.fn UnaryOperation.cosh w = ch1 at *
  field_simp

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting_holds_real : rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show Toolkit.ruleProductOfCoshPowersToDoubleAngle.HoldsOffAllCuts .real
  exact Section06_07_09.ruleProductOfCoshPowersToDoubleAngle_holdsOffAllCuts FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting_holds_off_all_cuts : rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting.HoldsOffAllCuts .complex := by
  show Toolkit.ruleProductOfCoshPowersToDoubleAngle.HoldsOffAllCuts .complex
  exact Section06_07_09.ruleProductOfCoshPowersToDoubleAngle_holdsOffAllCuts FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

open OSR.Calculus in
/-- `rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting.withConstantsOffCut with id := "integration.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut" }

/-- The heads of `rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut`. -/
noncomputable def rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewriting_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/
