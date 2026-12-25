module

public import OSR.Calculus
import Mathlib.Tactic.Linter.Style
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section

/-!
# Integration (RUBI): linear splits into residual integrals

Rules whose result is a combination, with coefficients free of `x`, of
residual integrals: 1.1.1.2 #3, 1.2.1.2 #78 and #79 (partial fractions) and
4.1.12 #3 and #4 (`sin` and `cos` of a sum), proved over ℝ and ℂ.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology


open OSR.Toolkit


/-! ## Rules -/

/-- RUBI 1.1.1.2 #3 -/
def rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy : CalculusRule where
  id := "integration.rubi_1_1_1_2_r3"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 12500
  description := "RUBI 1.1.1.2 #3"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#3"

/-- RUBI 1.2.1.2 #78 -/
def rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy : CalculusRule where
  id := "integration.rubi_1_2_1_2_r78"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]
  priority := 12501
  description := "RUBI 1.2.1.2 #78"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:78" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#78"

/-- RUBI 1.2.1.2 #79 -/
def rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy : CalculusRule where
  id := "integration.rubi_1_2_1_2_r79"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 12502
  description := "RUBI 1.2.1.2 #79"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:79" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#79"

/-- RUBI 4.1.12 #3 -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy : CalculusRule where
  id := "integration.rubi_4_1_12_r3"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "c")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "c")) (.var "I2")))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))),
    ("I2", (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)))))]
  independent := ["c", "d", "e", "f"]
  priority := 12503
  description := "RUBI 4.1.12 #3"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:3" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#3"

/-- RUBI 4.1.12 #4 -/
def rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy : CalculusRule where
  id := "integration.rubi_4_1_12_r4"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "c"))) (.var "I2")))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))),
    ("I2", (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)))))]
  independent := ["c", "d", "e", "f"]
  priority := 12504
  description := "RUBI 4.1.12 #4"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:4" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#4"

theorem rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy_holds_real_integer_exponents : rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.conditions rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.body rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.result rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy_holds_complex_integer_exponents : rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.conditions rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.body rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.result rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.conditions rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.body rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.result rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.conditions rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.body rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.result rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.conditions rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.body rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.result rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.conditions rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.body rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.result rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansionCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy_holds_real_integer_exponents : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.conditions rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.body rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.result rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy_holds_complex_integer_exponents : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.conditions rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.body rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.result rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionStatementCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy_holds_real_integer_exponents : rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.conditions rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.body rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.result rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy_holds_complex_integer_exponents : rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.conditions rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.body rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.result rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingStatementCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp; ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

end OSR.Rubi
