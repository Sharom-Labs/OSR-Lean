module

public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To042
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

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
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 13014
  description := "RUBI 4.1.4.2 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):31" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#31"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.body rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) = s := ⟨_, rfl⟩
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((-1) * env "C" * env "c") + ((-1) * (Complex.sin (env "e" + (env "f" * t))) * env "C" * env "d")) / ((ComplexFunctions.sqrt (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t)))))) * env "b" * env "d" * (env "c" + ((Complex.sin (env "e" + (env "f" * t))) * env "d")))) * (fsq (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t)))))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two

def Section04_01_04_02.leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "x")) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 12640
  description := "RUBI 4.1.4.2 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):29" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, FieldInterpretation.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.complex, DerivativeLaws.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "x")) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 13538
  description := "RUBI 4.1.4.2 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):30" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#30"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, FieldInterpretation.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.complex, DerivativeLaws.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two

def Section04_01_04_02.leftFactorOrSelfDuplicate : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.real, DerivativeLaws.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.real, DerivativeLaws.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.body rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_with_definedness _ ((rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2)
    ((rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2) (Section04_01_04_02.leftFactorOrSelfDuplicate (leftSummandOrSelf rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result))
    (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real, *]
  · trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real, *]
  · filter_upwards [hF] with v hv
    trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at hv ⊢
    tauto
  · filter_upwards [hF] with v hv
    trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at hv ⊢
    tauto
  · trigSimp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, eval, FieldInterpretation.real]
    have hr : 0 ≤ env "a"+env "b"*Real.sin (env "e"+env "f"*t) := by assumption
    have hsq := Real.sq_sqrt hr
    generalize Real.sqrt (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) = R at *
    generalize Real.sin (env "e"+env "f"*t) = S at *
    generalize hv : env "c"+env "d"*S = V at *
    field_simp [*]
    rw [← hv]
    linear_combination (norm := ring1) -(env "C")*(env "c"+env "d"*S)*hsq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I3", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 12733
  description := "RUBI 4.1.4.2 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):35" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#35"

/-- integration.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I3", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "C", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 13015
  description := "RUBI 4.1.4.2 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):36" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#36"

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

theorem rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, enp1, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hd]
  · simp only [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.result) = fun w => -(env "a" * env "C") * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C") * (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "C" * (Real.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Real.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkk, enp1, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hd]
  · simp only [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k +
        1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.result) = fun w => -(env "a" * env "C") * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C") * (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "C" * (Complex.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, enp1, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hd]
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result) = fun w => (env "b" * env "B" - env "a" * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
        (Real.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Real.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkk, enp1, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hd]
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k +
        1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result) = fun w => (env "b" * env "B" - env "a" * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
        (Complex.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.2 #37: rewriting as the same integral. -/
theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.conditions
      rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.body rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.result
      rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_real : rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_complex : rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.4.2 #38: rewriting as the same integral. -/
theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.conditions
      rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.body rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.result
      rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_real : rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_complex : rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.2 #35: splitting into three integrals. -/
theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
      rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hb10 hb20
  grind

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #36: splitting into three integrals. -/
theorem rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.body
      rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine ((((h1.const_mul _).neg).add (h2.const_mul _)).add (h3.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hg1 hb10 hb20
  grind

theorem rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H3, Ho1, -, -, -, -, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * f *
        (a - b) * (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * (a - b) *
        (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (A * b ^ 2 - B * a * b + C * a ^ 2) * (a * d * n + a * d + b * c * m + b * c
      + b * d * m * I.sin (e + f * x) + b * d * n * I.sin (e + f * x) + 2 * b * d * I.sin
      (e + f * x))) / ((m + 1) * (a - b) * (a + b) * (a * d - b * c))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hn7 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex := rubi04_01_04_02Rule027TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Ho1, -, -, -, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * f *
        (a - b) * (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * (a - b) *
        (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (A * b ^ 2 + C * a ^ 2) * (a * d * n + a * d + b * c * m + b * c + b * d * m
      * I.sin (e + f * x) + b * d * n * I.sin (e + f * x) + 2 * b * d * I.sin (e + f * x))) /
      ((m + 1) * (a - b) * (a + b) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex := rubi04_01_04_02Rule028TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.body
        rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨hn2, hn4⟩, ⟨⟨mul_ne_zero (H8) (H9), mul_ne_zero (H8) (H1)⟩, mul_ne_zero (H9) (H1)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.body
        rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨hn2, hn4⟩, ⟨⟨mul_ne_zero (H7) (H8), mul_ne_zero (H7) (H1)⟩, mul_ne_zero (H8) (H1)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule026ThreeTrigPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule026ThreeTrigPowersExpansion.conditions rubi04_01_04_02Rule026ThreeTrigPowersExpansion.body rubi04_01_04_02Rule026ThreeTrigPowersExpansion.result rubi04_01_04_02Rule026ThreeTrigPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule026ThreeTrigPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  refine ⟨⟨⟨hr1, H9, hn1⟩, ⟨Or.inr hp1.1, H9⟩, H10⟩, ⟨pow_ne_zero _ (H6), pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * X1) + X2 ^ 2) + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule026ThreeTrigPowersExpansion_holds_real : rubi04_01_04_02Rule026ThreeTrigPowersExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule026ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule026ThreeTrigPowersExpansion_holds_complex : rubi04_01_04_02Rule026ThreeTrigPowersExpansion.HoldsForAllExponents .complex := rubi04_01_04_02Rule026ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.conditions rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.body
        rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.result rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  refine ⟨⟨H9, H9, H10⟩, ⟨mul_ne_zero (H7) (H8), mul_ne_zero (H7) (H8)⟩, ?_⟩
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H10 (by
      linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_real : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_complex : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨H8, H8, H9⟩, ⟨mul_ne_zero (H6) (H7), mul_ne_zero (H6) (H7)⟩, ?_⟩
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.conditions rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.body rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.result rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H10 hn5)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn6 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn7 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn8 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn6) (hn7)
  have hn9 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero c d e f x H5 hn8
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn10 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
      (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
        (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H10 hn5)) ((L.root_ne_zero H11 hn10))) (hn4)
  have hn12 : d * f * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * I.root (a + b * I.sin (e + f * x)) 2 = d * f * I.root (a + b * I.sin
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H9) (H5)) ((L.root_ne_zero H10 hn5))
  refine ⟨⟨⟨Or.inr hp1.1, H11⟩, hn11⟩, ⟨⟨⟨H11, H10, hn12⟩, mul_ne_zero (by norm_num) (H9)⟩,
      fun _ => hn10, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.root (c + d * I.sin (e + f * x)) 2 * (a * d - b * c))) /
      (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H11
  refine eq_of_eq_add_mul_sub ((C * (2 * a * c * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) ^ 2 - a * d + b * c * I.sin (e + f * x) ^ 2 + b * c + 2 * b * d * I.sin
      (e + f * x) ^ 3)) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hs1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn5)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn10)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_04_02Rule033QuadraticInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.conditions rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.body rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.result rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H9 hn5)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn6 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn7 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn8 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn6) (hn7)
  have hn9 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero c d e f x H5 hn8
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn10 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
      (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
        (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H9 hn5)) ((L.root_ne_zero H10 hn10))) (hn4)
  have hn12 : d * f * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * I.root (a + b * I.sin (e + f * x)) 2 = d * f * I.root (a + b * I.sin
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) (H5)) ((L.root_ne_zero H9 hn5))
  refine ⟨⟨⟨Or.inr hp1.1, H10⟩, hn11⟩, ⟨⟨⟨H10, H9, hn12⟩, mul_ne_zero (by norm_num) (H8)⟩,
      fun _ => hn10, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.root (c + d * I.sin (e + f * x)) 2 * (a * d - b * c))) /
      (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((C * (2 * a * c * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) ^ 2 - a * d + b * c * I.sin (e + f * x) ^ 2 + b * c + 2 * b * d * I.sin
      (e + f * x) ^ 3)) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hs1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn10)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_04_02Rule034QuadraticBinomialInSinOverTwoSqrtsOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting with
  id := rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
        rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.sin (e + f * x)) (e := p + -1) (r := P.pow (I.sin (e + f * x)) p *
      (I.sin (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.sin (e + f * x)) p) m := (show b * P.pow (I.sin
      (e + f * x)) p = b * P.pow (I.sin (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.sin (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.sin (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.sin (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.sin (e + f * x)) p) m * (b * P.pow (I.sin (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.sin (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.sin
      (e + f * x)) (m * p) * (b * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.sin (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.sin (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.cos (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting with
  id := rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.conditions rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.body
        rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.result rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate, rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := p + -1) (r := P.pow (I.cos (e + f * x)) p *
      (I.cos (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.cos (e + f * x)) p) m := (show b * P.pow (I.cos
      (e + f * x)) p = b * P.pow (I.cos (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.cos (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.cos (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.cos (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.cos (e + f * x)) p) m * (b * P.pow (I.cos (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.cos
      (e + f * x)) (m * p) * (b * I.cos (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.cos (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.cos (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.sin (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_real : rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewriting with
  id := rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body
        rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.sin (e + f * x)) (e := p + -1) (r := P.pow (I.sin (e + f * x)) p *
      (I.sin (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.sin (e + f * x)) p) m := (show b * P.pow (I.sin
      (e + f * x)) p = b * P.pow (I.sin (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.sin (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.sin (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.sin (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.sin (e + f * x)) p) m * (b * P.pow (I.sin (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.sin (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.sin
      (e + f * x)) (m * p) * (b * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.sin (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.sin (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.cos (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewriting with
  id := rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate.conditions rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate.body
        rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate.result rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate, rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := p + -1) (r := P.pow (I.cos (e + f * x)) p *
      (I.cos (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.cos (e + f * x)) p) m := (show b * P.pow (I.cos
      (e + f * x)) p = b * P.pow (I.cos (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.cos (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.cos (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.cos (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.cos (e + f * x)) p) m * (b * P.pow (I.cos (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.cos
      (e + f * x)) (m * p) * (b * I.cos (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.cos (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.cos (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.sin (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate_holds_real : rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.conditions rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.body rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.result rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨H8, H8, H9⟩, ⟨mul_ne_zero (H6) (H7), mul_ne_zero (H6) (H7)⟩, ?_⟩
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn5)
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn7 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_real : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.HoldsForAllExponents .real := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_complex : rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy.HoldsForAllExponents .complex := rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy, rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule031QuadraticInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_complex : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_real : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion, rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion_holds_complex : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion, rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion_holds_real : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion, rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion, rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
