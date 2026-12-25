module

public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To096
public import OSR.SymDeriv
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

theorem Section06_07_09.rewriting_holds_of_pointwise_eq {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    {F H : Expr} {cs : List Condition}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, assignmentWithIntegralValues] using slopes ("I1", H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp (v : ℂ) (h : Complex.cosh v ≠ 0) :
    1 + Complex.exp (2*v) ≠ 0 ∧ Complex.tanh v = 1 - 2*(1 + Complex.exp (2*v))⁻¹ := by
  have eq : 1 + Complex.exp (2*v) = 2*Complex.exp v*Complex.cosh v := by
    rw [Complex.cosh, Complex.exp_neg, two_mul v, Complex.exp_add]
    field_simp [Complex.exp_ne_zero]
    ring
  have denom : 1 + Complex.exp (2*v) ≠ 0 := by rw [eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) h
  refine ⟨denom, ?_⟩
  rw [Complex.tanh_eq_sinh_div_cosh, eq]
  field_simp [Complex.exp_ne_zero,h]
  rw [Complex.sinh, Complex.cosh, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

theorem rubi06_07_09Rule045SinhTimesTanhRewriting_holds_complex_integer_exponents : rubi06_07_09Rule045SinhTimesTanhRewriting.Holds .complex := by
  apply Section06_07_09.rewriting_holds_of_pointwise_eq FieldInterpretation.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.sinh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

theorem rubi06_07_09Rule048CoshTimesTanhRewriting_holds_complex_integer_exponents : rubi06_07_09Rule048CoshTimesTanhRewriting.Holds .complex := by
  apply Section06_07_09.rewriting_holds_of_pointwise_eq FieldInterpretation.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.cosh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section06_07_09.coth_eq_one_sub_two_div_one_sub_exp (v : ℝ) (hv : Real.sinh v ≠ 0) :
    1 - Real.exp (2*v) ≠ 0 ∧
    RealFunctions.coth v = 1 - 2*(1 - Real.exp (2*v))⁻¹ := by
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have denom : 1 - Real.exp (2*v) ≠ 0 := by
    intro h
    have e : Real.exp (2*v) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective e
    exact v0 (by linarith)
  refine ⟨denom, ?_⟩
  rw [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, one_div, inv_div]
  rw [show Real.exp (2*v) = Real.exp v * Real.exp v by rw [two_mul, Real.exp_add]] at denom ⊢
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [Real.sinh_eq, Real.exp_neg] at hv
  field_simp [Real.exp_ne_zero, denom] at hv ⊢
  ring_nf at hv ⊢
  all_goals grind

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9910
  description := "RUBI 6.7.9 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#26"

/-- integration.rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9911
  description := "RUBI 6.7.9 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#27"

/-- integration.rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9912
  description := "RUBI 6.7.9 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#28"

/-- integration.rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9913
  description := "RUBI 6.7.9 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:29" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#29"

/-- integration.rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9914
  description := "RUBI 6.7.9 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:30" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#30"

/-- integration.rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9915
  description := "RUBI 6.7.9 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:31" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#31"

/-- integration.rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9916
  description := "RUBI 6.7.9 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#32"

/-- integration.rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9917
  description := "RUBI 6.7.9 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#33"

/-- integration.rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9918
  description := "RUBI 6.7.9 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#34"

/-- integration.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19305
  description := "RUBI 6.7.9 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#49"

/-- integration.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19050
  description := "RUBI 6.7.9 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#50"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule045SinhTimesTanhRewriting_holds_real_integer_exponents : rubi06_07_09Rule045SinhTimesTanhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule045SinhTimesTanhRewriting.conditions rubi06_07_09Rule045SinhTimesTanhRewriting.body rubi06_07_09Rule045SinhTimesTanhRewriting.result rubi06_07_09Rule045SinhTimesTanhRewriting.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi06_07_09Rule048CoshTimesTanhRewriting_holds_real_integer_exponents : rubi06_07_09Rule048CoshTimesTanhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule048CoshTimesTanhRewriting.conditions rubi06_07_09Rule048CoshTimesTanhRewriting.body rubi06_07_09Rule048CoshTimesTanhRewriting.result rubi06_07_09Rule048CoshTimesTanhRewriting.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_real_neg_one, RealFunctions.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, RealFunctions.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cosh (env "c" + env "d" * t)) ^ (q) =
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, ep1', hm0, hk1, hq1', Toolkit.intValue_real_neg_one, RealFunctions.sech] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) * ((Real.cosh (env "c" + env "d" * t))⁻¹) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.tanh (env "c" + env "d" * t)) ^ (k) =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.coth, RealFunctions.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, ep1', hm0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch,
          huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', RealFunctions.coth, RealFunctions.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule028LinearPowerTimesCschPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) * ((Real.sinh (env "c" + env "d" * t))⁻¹) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1', Toolkit.intValue_real_neg_one,
          RealFunctions.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, RealFunctions.coth]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule029LinearPowerTimesCoshPowerTimesCothPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cosh (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.cosh (env "c" + env "d" * t)) ^ (q) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1', Toolkit.intValue_real_neg_one]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q * (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : (Real.sinh (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.sinh (env "c" + env "d" * t)) ^ (q) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.tanh (env "c" + env "d" * t)) ^ (k) =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hchw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1',
          Toolkit.intValue_complex_neg_one, hchw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q + 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, ep1', Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hcht, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sinh (env "c" + env "d" * t)) ^ (q + 1) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (q) * (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Complex.tanh (env "c" + env "d" * t)) ^ (k) =
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.conditions rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body
    rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.result rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.coth, RealFunctions.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, ep1, hm0, hk0, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch, huw]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.coth, RealFunctions.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule031LinearPowerTimesCschPowerTimesCothPowerOverLinearInSinhExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth, RealFunctions.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, ep1, hm0, hq0, hk0, hq1, Toolkit.intValue_real_neg_one,
          RealFunctions.sech] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q * (Real.tanh (env "c" + env "d" * t)) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule032LinearPowerTimesSechPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.csch, RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, hm0, hq0, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech, huw]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.csch, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.csch, RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, hm0, hk0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech,
          huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.csch, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- RUBI rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.conditions rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.body rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.result rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.integrals
      rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule C _ (rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.integrals.head!.2) (rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hkn]
    try field_simp

theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.Holds .real := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.Holds .complex := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

/-- RUBI rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.conditions rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.body rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.result rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.integrals
      rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule C _ (rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.integrals.head!.2) (rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hkn]
    try field_simp

theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.Holds .real := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.Holds .complex := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion, rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate]) (by simp)
    rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion, rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate]) (by simp)
    rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution, rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution, rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule041TwoSinhPowersRewriting.conditions rubi06_07_09Rule041TwoSinhPowersRewriting.body rubi06_07_09Rule041TwoSinhPowersRewriting.result rubi06_07_09Rule041TwoSinhPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule041TwoSinhPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_real : rubi06_07_09Rule041TwoSinhPowersRewriting.HoldsForAllExponents .real := rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_complex : rubi06_07_09Rule041TwoSinhPowersRewriting.HoldsForAllExponents .complex := rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule042TwoCoshPowersRewriting.conditions rubi06_07_09Rule042TwoCoshPowersRewriting.body rubi06_07_09Rule042TwoCoshPowersRewriting.result rubi06_07_09Rule042TwoCoshPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule042TwoCoshPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_real : rubi06_07_09Rule042TwoCoshPowersRewriting.HoldsForAllExponents .real := rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_complex : rubi06_07_09Rule042TwoCoshPowersRewriting.HoldsForAllExponents .complex := rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.conditions rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.body rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.result rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_real : rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.HoldsForAllExponents .real := rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_complex : rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.HoldsForAllExponents .complex := rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.conditions rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.body rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.result rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_real : rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.HoldsForAllExponents .real := rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_complex : rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.HoldsForAllExponents .complex := rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
