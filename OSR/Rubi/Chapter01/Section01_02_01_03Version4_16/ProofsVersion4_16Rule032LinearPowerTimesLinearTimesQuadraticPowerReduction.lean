module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_five

theorem Section01_02_01_03Version4_16.intValue_intCast_sub_two (k : ℤ) : intValue? ((k : ℂ) + (-2)) = some (k + (-2)) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_five
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_two

theorem Section01_02_01_03Version4_16.intValue_intCast_sub_one (k : ℤ) : intValue? ((k : ℂ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_five
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_two
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one

theorem Section01_02_01_03Version4_16.intValue_intCast_add_two (k : ℤ) : intValue? ((k : ℂ) + (2)) = some (k + (2)) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_five
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_two
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_intCast

theorem Section01_02_01_03Version4_16.intValue_four_sub_one : intValue? (4 + -1 : ℂ) = some 3 := by norm_num

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)]
  priority := 18302
  description := "RUBI 1.2.1.3 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#32"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_three
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_four
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_five
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_two
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_sub_one
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one
attribute [local simp] _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_intCast_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two_add_neg_one _root_.OSR.Rubi.Section01_02_01_03Version4_16.intValue_four_sub_one

set_option maxHeartbeats 1800000 in
theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hm] at ht
  have hmcast : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hp] at ht
  have hpcast : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hmcast, hpcast] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.complex, FieldInterpretation.complex, Expr.varList, hmcast, hpcast]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := complex_zpow_add_one_of_neg_imp_ne_zero (z := env "a" + env "b" * t + env "c" * t^2) (k := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at ht
  have hpcast : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hmcast, hpcast, intValue?_eq_some_iff] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, hmcast, hpcast, intValue?_eq_some_iff]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := real_zpow_add_one_of_neg_imp_ne_zero (x := env "a" + env "b" * t + env "c" * t^2) (m := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #32: the residual version of #24. -/
theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, ⟨hc, hn⟩, ⟨-, he⟩, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)).add
    (hΦ.const_mul ((m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * e * (m + 2 * p + 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * e * (m + 2 * p + 2))
    (mul_ne_zero (mul_ne_zero hc he) hn)
  generalize (c * e * (m + 2 * p + 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  have hk : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX +
    (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) * (2 * c * f + -(b * g))) * U * W * hk

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h3 := h (.or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0))) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h3 := h (.or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0))) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h3 := h (.or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0))) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h3 := h (.or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0))) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents
