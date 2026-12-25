module

public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To058
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12831
  description := "RUBI 4.3.2.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#19"

/-- integration.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int 2))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13061
  description := "RUBI 4.3.2.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:20" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#20"

/-- integration.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12690
  description := "RUBI 4.3.2.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#3"

/-- integration.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12830
  description := "RUBI 4.3.2.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#4"

/-- integration.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13147
  description := "RUBI 4.3.2.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:7" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#7"

/-- integration.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12922
  description := "RUBI 4.3.2.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:8" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#8"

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

theorem rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.conditions rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.body rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.result rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "c") + (env "b" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.conditions rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.body rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.result rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "c") + (env "b" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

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

theorem rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.conditions rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "c" + env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a")
      (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.real] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hf, hD w hw]
  · have hC := hD t hF.self_of_nhds
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result) =
        fun w => (env "a" * env "c" - env "b" * env "d") * w +
          env "b" * env "d" * Real.tan (env "e" + env "f" * w) * (env "f")⁻¹ := by
      funext w; simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]; ring_nf; simp
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) *
          (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) := by
      simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.real]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).const_mul _).add ((((Real.hasDerivAt_tan hC).comp t
      (hasDerivAt_const_add_mul_variable _ _ t)).const_mul (env "b" * env "d")).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC hC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC - S * C * hrel

theorem rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.conditions rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "c" + env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a")
      (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hf, hD w hw]
  · have hC := hD t hF.self_of_nhds
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result) =
        fun w => (env "a" * env "c" - env "b" * env "d") * w +
          env "b" * env "d" * Complex.tan (env "e" + env "f" * w) * (env "f")⁻¹ := by
      funext w; simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]; ring_nf; simp
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) *
          (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) := by
      simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.complex]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).const_mul _).add ((((Complex.hasDerivAt_tan hC).comp t
      (hasDerivAt_const_add_mul_variable _ _ t)).const_mul (env "b" * env "d")).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC hC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC - S * C * hrel

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result) = fun w => (env "a" * env "c" - env "b" * env "d") * w +
            env "b" * env "d" * Real.tan (env "e" + env "f" * w) * (env "f")⁻¹ +
            (env "b" * env "c" + env "a" * env "d") * Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t h0
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result) = fun w => (env "a" * env "c" - env "b" * env "d") * w +
            env "b" * env "d" * Complex.tan (env "e" + env "f" * w) * (env "f")⁻¹ +
            (env "b" * env "c" + env "a" * env "d") * Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t h0
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "d" *
            (2 * env "b" * env "c" - env "a" * env "d") * w * (env "b" ^ 2)⁻¹ + env "d" ^ 2 *
            (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" - env "a" * env "d") ^ 2 *
            (env "b" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine (((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate.result) = fun w => env "d" *
            (2 * env "b" * env "c" - env "a" * env "d") * w * (env "b" ^ 2)⁻¹ + env "d" ^ 2 *
            (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" - env "a" * env "d") ^ 2 *
            (env "b" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine (((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn1 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hc3 := hc (.ne (.app2 .mul (.var "f") (.var "m")) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn3_0 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, hn3_0, hn3_1] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m - 1) *
        (((env "a" * env "c") + (((-1) * env "b") * env "d")) +
        (((env "b" * env "c") + (env "a" * env "d")) * Real.tan ((env "e" + (env "f" * t)))))) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result) =
            fun w => ((env "d" *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * env "m"))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t))))) := by
      simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) (m -
          1) 1 (Or.inr (by omega))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    rw [eA]
    have hn3_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn1 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hc3 := hc (.ne (.app2 .mul (.var "f") (.var "m")) (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn3_0 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, hn3_0, hn3_1] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m - 1) *
        (((env "a" * env "c") + (((-1) * env "b") * env "d")) +
        (((env "b" * env "c") + (env "a" * env "d")) *
        Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result) =
            fun w => ((env "d" *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * env "m"))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t))))) := by
      simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) (m -
          1) 1 (Or.inr (by omega))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    rw [eA]
    have hn3_1c : ((m : ℤ) : ℂ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn1 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn3_0 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn1, hn3_0,
        hn3_1] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "a" * env "c") + (env "b" * env "d")) +
        (((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result) =
            fun w => ((((env "b" * env "c") + (((-1) * env "a") * env "d")) *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t))))) := by
      simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn1 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
  have hn3_0 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn1, hn3_0,
        hn3_1] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "a" * env "c") + (env "b" * env "d")) +
        (((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result) =
            fun w => ((((env "b" * env "c") + (((-1) * env "a") * env "d")) *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t))))) := by
      simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "a" * (env "c") ^ 2) + (((2 * env "b") * env "c") * env "d")) +
        (((-1) * env "a") * (env "d") ^ 2)) +
        (((-1) *
        (((env "b" * (env "c") ^ 2) + (((((-1) * 2) * env "a") * env "c") * env "d")) +
        (((-1) * env "b") * (env "d") ^ 2))) * Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result) =
            fun w => (((((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2 *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "a" * (env "c") ^ 2) + (((2 * env "b") * env "c") * env "d")) +
        (((-1) * env "a") * (env "d") ^ 2)) +
        (((-1) *
        (((env "b" * (env "c") ^ 2) + (((((-1) * 2) * env "a") * env "c") * env "d")) +
        (((-1) * env "b") * (env "d") ^ 2))) * Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result) =
            fun w => (((((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2 *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #16: splitting into two integrals. -/
theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.conditions
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.body rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.result
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (m + 1) = P.pow (b * I.tan (e + f * t)) m *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : c ^ 2 + d ^ 2 = w1 at *
  field_simp

theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_real : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.conditions
      rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.body rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.result
      rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, ha, hc⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := h4.mono fun x h => fc.tan_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have hv : ∀ᶠ x in 𝓝 t, I.fn .sec (e + f * x) ≠ 0 := h3.mono fun x h => by
    rw [fc.sec_eq]
    exact inv_ne_zero h
  have e2 : (a + b * I.tan (e + f * t)) ^ M * (c + d * I.tan (e + f * t)) ^ M =
      (a ^ M * c ^ M) * (I.fn .sec (e + f * t) ^ 2) ^ M := by
    by_cases hM0 : M = 0
    · simp [hM0]
    replace q1 : b * c + a * d = 0 := q1.resolve_left (Int.cast_ne_zero.2 hM0)
    replace q2 : a ^ 2 + b ^ 2 = 0 := q2.resolve_left (Int.cast_ne_zero.2 hM0)
    have hbd : b * d = a * c := by
      apply mul_left_cancel₀ ha
      linear_combination b * q1 - c * q2
    have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x))
      = (a * c) * I.fn .sec (e + f * x) ^ 2 := by
      intro x s0
      have hs := fc.sq (e + f * x)
      rw [fc.tan_eq, fc.sec_eq]
      field_simp
      linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * I.cos (e + f * x) * q1 + a
        * c * hs
    rw [← mul_zpow, e1 t h3.self_of_nhds, mul_zpow, mul_zpow]
  refine ⟨⟨⟨h3.mono fun x h => fc.sec_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq_add_int (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.tan (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.tan (e + f * t)) n * e2
    | grind

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_real : rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_complex : rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.1 #7: lowering `m` by 1. -/
theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.2.1 #8: raising `m` by 1. -/
theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.2.1 #20: raising `m` by 1. -/
theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.2.1 #21: rewriting as another integral. -/
theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions
      rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
      rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn4, hn5, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn3 hn4 hn5 hb20
  grind

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
    rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((env "c") ^ 2 + ((-1) * (env "d") ^ 2)) +
        (((2 * env "c") * env "d") * Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result) =
            fun w => (((env "d") ^ 2 *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body
    rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  have hn3_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (((env "c") ^ 2 + ((-1) * (env "d") ^ 2)) +
        (((2 * env "c") * env "d") * Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.result) =
            fun w => (((env "d") ^ 2 *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ 2 := by
      simp [rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

/-- 4.3.2.1 #5 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body) *
        v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #6 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body) *
        v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #21 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #26 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #27 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.x rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.conditions rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.body rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.result
      rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.integrals rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have he1 : env "b" * env "c" + env "a" * env "d" = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have he3 : env "b" * env "d" = env "a" * env "c" := mul_left_cancel₀ h0a <| by
      linear_combination env "b" * he1 - env "c" * he
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "c") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "c"), 1, hr0, (mul_ne_zero
      h0a h0c), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g1
    have g3 : (env "c" + (env "d" * I.tan u)) = N.monomial (-1) 1 (-2) 0 := N.mon_of_mul ha (by
          rw [hb]
          simp only [zpow_ofNat]
          linear_combination I.tan u * he1 + I.tan u ^ 2 * he3)
      hq
    have vg3 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "c" + (env "d" * I.tan w))) hφ).trans g3
    exact MonomialQuotientValue.congr (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env
      "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.shift_exponent (m := "n") (z := -1) K (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm)))) vg3 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "n" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "n" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution .complex :=
  rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have he : env "c" ^ 2 + env "d" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 2) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "c") (by decide) (by decide)) (.var (m :=
      "d") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "d") (by decide) (by decide)) h0d _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "c" + env "d" * I.tan u) * (env "d" ^ 2 + env "c" * (env "d" * I.tan u)) = env
      "c" * env "d" ^ 2 * I.cos u ^ (-2 : ℤ) := by
      linear_combination env "d" * I.tan u * he + env "c" * env "d" ^ 2 * hq0
    have hr0 : (env "c" + env "d" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (mul_ne_zero h0c (pow_ne_zero 2 h0d)) (zpow_ne_zero _
      hcos))
    refine ⟨hcos, hcos, (env "c" + env "d" * I.tan u), (env "c" * env "d" ^ 2), 1, hr0,
      (mul_ne_zero h0c (pow_ne_zero 2 h0d)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb
      hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "d" * I.tan u) (env "d" * I.tan u) (one_mul _)
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (P.pow (env "d") ((2 : ℤ) : 𝕜) + (env "c" * (env "d" * I.tan u))) = N.monomial (-1) 1 (-2)
      0 := N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat, K.pow_two]
          linear_combination env "d" * I.tan u * he)
      hq
    have g2 : (env "c" + (env "d" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "c" + (env "d" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_monomial_right vg2 (.of_equalValues (.pow (.of_value ⟨trivial, ⟨⟨trivial,
      ((ConstantValue.inv K (.var (m := "d") (by decide) (by decide)) h0d) _ (.update (x := "x") (N := "I1")
      _)).1⟩, trivial⟩⟩ (.trans (show (env "a" + ((env "b" * P.pow (env "d") ((-1 : ℤ) : 𝕜)) * (env
      "d" * I.tan u))) = (env "a" + (env "b" * I.tan u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "a" + (env "b" * I.tan w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K ⟨⟨(definedWithPowers_square trivial), ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution .complex :=
  rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, Ho1, H2⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  have hv2 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H2)) (hn1)
  refine ⟨⟨H5, hp2.1⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hv2)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * (a * d - b * c)) / (2 * a * b *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0), .ne (.var "m") (.int 0)]}

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, -, H2, H3⟩ := hc
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨H6, H5⟩, ⟨⟨⟨⟨H6, H5⟩, mul_ne_zero (H2) (H3)⟩, hv1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * d) / (b * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction with
  id := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, Ho1, hq1, H2⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-1 : 𝕜) ≠ 0) (by linear_combination h0 - (-1) * Ho1'))
  have hn2 : 2 * a ^ 3 * f * m ≠ 0 := by
    rw [show 2 * a ^ 3 * f * m = 2 * f * m * a ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H5, hp2.1⟩, H5⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m *
      (a ^ 2 * c ^ 2 + 4 * a ^ 2 * c * d * I.tan (e + f * x) + 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) ^ 2 - a ^ 2 * d ^ 2 + 4 * a * b * c * d * I.tan
      (e + f * x) ^ 2 + 2 * a * b * c * d + 2 * a * b * d ^ 2 * I.tan
      (e + f * x) ^ 3 + b ^ 2 * d ^ 2 * I.tan (e + f * x) ^ 2 + b ^ 2 * d ^ 2))) / (2 * a ^ 3 *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "f")
      (.int 0)]}

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * ((-n) + -1 * 1) * (a * c + -1 * b * d) ≠ 0 := by
    rw [show f * ((-n) + -1 * 1) * (a * c + -1 * b * d) = (-1) * (n + 1) * f *
        (a * c - b * d) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hv2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * a * d * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2)) /
      ((a + b * I.tan (e + f * x)) ^ 2 * (a * c - b * d))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : (-n) + -1 * 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-n) + -1 * 1 = D2 at *
  generalize eD3 : a * c + -1 * b * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (2) * h0)) (fun Ho1' =>
      (by norm_num : (1 / 2 : 𝕜) ≠ 0) (by linear_combination h0 - (1) * Ho1'))
  have hn2 : 2 * b * f * (-n) ≠ 0 := by
    rw [show 2 * b * f * (-n) = (-2) * b * f * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  refine ⟨⟨⟨H6, hp3.1⟩, H6, hp4.1⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, H7⟩, hn2⟩, mul_ne_zero (by norm_num)
      (pow_ne_zero _ (hv1))⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * b * c * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * b ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction, rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction, rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule022SquareOfLinearInTanOverLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction, rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction, rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction, rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction, rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm_holds_complex_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm, rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate]) (by simp)
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm_holds_real_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm, rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate]) (by simp)
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction, rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction, rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents
