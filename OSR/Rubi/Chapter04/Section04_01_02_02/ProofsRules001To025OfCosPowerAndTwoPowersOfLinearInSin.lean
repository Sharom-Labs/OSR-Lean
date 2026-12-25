module

public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To095
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules026To050OfPowerOfLinearInSinAndCosPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

def Section04_01_02_02.sampleWithPThreeAndABNOne {K : Type} [OfNat K 3] [One K] [Zero K] (s : String) : K :=
  if s = "p" then 3 else if s = "n" ∨ s = "a" ∨ s = "b" then 1 else 0

end

section
open Calculus

def rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopy : CalculusRule := { rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansionListCopyCopy with
  conditions := [(Condition.int (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 1))) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1))))), (.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression
    "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "n")), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))
    (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)) (.ge (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)) (.gt (Toolkit.sumExpression
    (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.variableExpression
    "n") (Toolkit.integerExpression 0)) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.ge (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.ge (Toolkit.productExpression
    (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "n")) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p"))) (.ge (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))), (.or (.or
    (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0))), (.or (.or (.gt (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.integerExpression 1)) (Toolkit.powerExpression (Toolkit.integerExpression 2)
    (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "n")) (.gt (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "p")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 3))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "n")))) (.ge (Toolkit.productExpression
    (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "n"))),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    assignmentWithIntegralValues, Real.sin_pi_div_two, Real.sqrt_pos])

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "x"))) (.var "n"))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19101
  description := "RUBI 4.1.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:1" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (ds : ∀ z, HasDerivAt I.sin (I.cos z) z) :
    SubstitutionHolds I "x" rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have g := hc _ (show rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Condition.Holds, Defined, eval] at g
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Defined, eval] at ht
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := ht
  let z := env "e"+env "f"*t
  let v := env "b"*I.sin z
  have sub : env "c"+env "d"*(env "b")⁻¹*v = env "c"+env "d"*I.sin z := by dsimp [v]; field_simp [g.1]
  have du : m<0 → ∀ᶠ w in 𝓝 v, env "a"+w≠0 :=
    fun h => (continuousAt_const.add continuousAt_id).eventually_ne (dm h)
  have dw : n<0 → ∀ᶠ w in 𝓝 v, env "c"+env "d"*(env "b")⁻¹*w≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "c"+env "d"*(env "b")⁻¹*v ≠ 0 by rw [sub]; exact dn h)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dV := ((ds z).comp t dz).const_mul (env "b")
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, hm, hn]
  refine ⟨g, ⟨du,g.1,dw⟩, _, dV, ?_⟩
  dsimp [v,z] at sub
  rw [sub]
  field_simp [g.1,g.2]
  ring

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.Holds .real := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.Holds .complex := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion with
  id := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.int (.var "n")), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.var "n") (.int 0))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.var "n") (.int 0))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.var "n") (.int 0))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.var "n") (.int 0))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n"))))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_integrand_eq_result_algebraically (a b d s w v : ℝ) (hd : d ≠ 0) :
  ((w*v)*(a+(b*s))) =
  ((a*(w*v))+((b*(d)⁻¹)*(w*(v*(d*s))))) := by
  field_simp [hd]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.body (rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t source
  have repair := guards _ (show rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨p,hp,pd⟩,n,hn,nd⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (Real.sin (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair

  norm_num [-mul_inv_rev,-inv_pow] at nStep1
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift1]
  and_intros <;> first | (solve | simpa only [nStep1,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; exact nd (by omega))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "m") (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0)]
  priority := 13592
  description := "RUBI 4.1.2.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:16" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.body rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  have negp10 : (p + 1) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedm8 := cast_succ_mul_zpow_succ ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := zpow_succ_mul_self_eq ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := cast_succ_mul_zpow_succ ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := zpow_succ_mul_self_eq ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    have stepp9 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) p ok
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    generalize ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 13734
  description := "RUBI 4.1.2.2 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:23" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#23"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) (rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.real.toInt? ((env "p" + 1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + 1) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "p" + 2)) = some (p + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "m") (.int (-1))) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (-1 : ℤ) < m := by
    change ((-1) : ℝ) < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have g2 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have G2 : (p : ℤ) < -1 := by
    change (env "p" : ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have hCprod := domp (by omega)
  have hC : FieldInterpretation.real.cos (env "e" + env "f"*t) ≠ 0 := (mul_ne_zero_iff.mp hCprod).2
  have nzm : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    have trig : (FieldInterpretation.real.sin (env "e" + env "f"*t))^2 + (FieldInterpretation.real.cos (env "e" + env "f"*t))^2 = 1 := Real.sin_sq_add_cos_sq _
    have ha : env "a" ≠ 0 := by clear * - g3; tauto
    intro hz
    have hh : (env "b")^2 * (FieldInterpretation.real.cos (env "e" + env "f"*t))^2 = 0 := by linear_combination (env "b")^2*trig + (env "a" - env "b"*(FieldInterpretation.real.sin (env "e" + env "f"*t)))*hz - g0
    rcases mul_eq_zero.mp hh with hb | hcos
    · have hb0 : env "b" = 0 := (pow_eq_zero_iff (by decide)).mp hb
      exact ha (by simpa [hb0] using hz)
    · exact hC ((pow_eq_zero_iff (by decide)).mp hcos)
  have negm8 : (m - 1) < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm8 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negp10 : (p + 1) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  have negp11 : (p + 2) < 0 → ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp11 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 2) := by
    by_cases h : (p + 2) < 0
    · exact Or.inl (negp11 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp11 posp11
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hp, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have stepm8 : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^m = ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1)*((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t)))))) (m - 1) ok
    have stepp9 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) p ok
    have stepp10 : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 2) = ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^(p + 1)*((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) := by
      have ix : (p + 1) + 1 = (p + 2) := by omega
      have ok : ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ (p + 1) + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t))))) (p + 1) ok
    simp only [stepm8] at *
    simp only [stepp10] at *
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at ⊢
    generalize ((env "g" * FieldInterpretation.real.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.body rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex _ _ ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.complex.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  have u0 : FieldInterpretation.complex.toInt? ((env "p" + 1)) = some (p + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.complex.toInt? (((env "p" + 1) + (-1))) = some p :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.complex.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.complex.toInt? (0 : ℂ) = some (0) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some (1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some (2) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some (3) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some (4) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have domp : p < 0 → ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okp : ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (domp h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  have negp10 : (p + 1) < 0 → ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domp
  have posp10 : ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (p + 1) := by
    by_cases h : (p + 1) < 0
    · exact Or.inl (negp10 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negp10 posp10
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, u0, u1, u2, u3, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))^2 = 1 := Complex.sin_sq_add_cos_sq _
    have weightedm8 := cast_succ_mul_zpow_succ ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := zpow_succ_mul_self_eq ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := cast_succ_mul_zpow_succ ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := zpow_succ_mul_self_eq ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    have stepp9 : ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t)))))^(p + 1) = ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t)))))^p*((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) := by
      have ix : p + 1 = (p + 1) := by omega
      have ok : ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) ≠ 0 ∨ p + 1 ≠ 0 := by
        nextPower okp
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t))))) p ok
    simp only [stepp9] at *
    generalize ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * FieldInterpretation.complex.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    generalize ((env "g" * FieldInterpretation.complex.cos ((env "e" + (env "f" * t)))))^p = P9 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "b") (.int 3)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0)]
  priority := 13121
  description := "RUBI 4.1.2.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:25" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#25"

/-- integration.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12888
  description := "RUBI 4.1.2.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:6" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#6"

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

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Real.cos (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, hkp, hkn]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, hkp, en1]
      exact ⟨h.1, fun h' => h.2 (by omega)⟩
  · filter_upwards with w
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkp, hkn]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkp, en1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body =
        (env "g" * Real.cos (env "e" + env "f" * t)) ^ q *
            (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkp, hkn]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "d" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : k < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) k
      · lift k to ℕ using (by omega)
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "g" * Real.cos (env "e" + env "f" * t)) ^ q = P
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    field_simp

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body →
      (q < 0 → env "g" * Complex.cos (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, hkp, hkn]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, hkp, en1]
      exact ⟨h.1, fun h' => h.2 (by omega)⟩
  · filter_upwards with w
    simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkp, hkn]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkp, en1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body =
        (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q *
            (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkp, hkn]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "d" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : k < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) k
      · lift k to ℕ using (by omega)
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "g" * Complex.cos (env "e" + env "f" * t)) ^ q = P
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have ivln3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hr0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : (2 * env "m") + 3 ≠ 0 := by
    have h := hc2
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr0 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl3] at h hn2_0 hn2_1 hn2_2 hda ⊢
    try tauto
  · simp only [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) *
        (((env "b" * env "c") + (((2 * env "a") * env "d") * (env "m" + 1))) +
        (((((-1) * env "b") * env "d") * ((2 * env "m") + 3)) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) =
            fun w => ((((2 * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b") ^ 2 * env "f") * ((2 * env "m") + 3)))⁻¹) +
            (1 * (((env "b") ^ 3 * ((2 * env "m") + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl3,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body =
        ((Real.cos ((env "e" + (env "f" * t)))) ^ 2 *
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((2 *
        ((env "b" * env "c") +
        (((-1) * env "a") *
        env "d"))))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdzm (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "b") ^ 2 * env "f") * ((2 * env "m") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn2_2c : (2 * ((m : ℤ) : ℝ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-2*env "a"*env "b"^2*env "d" - env "b"^3*env "c" -
          3*env "b"^3*env "d"*S) * hP +
          (2*env "a"*env "d" + env "b"*env "c" + 3*env "b"*env "d"*S) * hr0
    · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-2*env "a"^2*env "b"^2*env "d"*env "f"*Pm*((m : ℤ) : ℝ) -
          2*env "a"^2*env "b"^2*env "d"*env "f"*Pm - env "a"*env "b"^3*env "c"*env "f"*Pm -
          4*env "a"*env "b"^3*env "d"*env "f"*Pm*S*((m : ℤ) : ℝ) -
          5*env "a"*env "b"^3*env "d"*env "f"*Pm*S - env "b"^4*env "c"*env "f"*Pm*S -
          2*env "b"^4*env "d"*env "f"*Pm*S^2*((m : ℤ) : ℝ) - 3*env "b"^4*env "d"*env "f"*Pm*S^2) *
          hP + (2*env "a"^2*env "d"*env "f"*Pm*((m : ℤ) : ℝ) + 2*env "a"^2*env "d"*env "f"*Pm +
          env "a"*env "b"*env "c"*env "f"*Pm +
          4*env "a"*env "b"*env "d"*env "f"*Pm*S*((m : ℤ) : ℝ) +
          5*env "a"*env "b"*env "d"*env "f"*Pm*S + env "b"^2*env "c"*env "f"*Pm*S +
          2*env "b"^2*env "d"*env "f"*Pm*S^2*((m : ℤ) : ℝ) + 3*env "b"^2*env "d"*env "f"*Pm*S^2) *
          hr0

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have ivln3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hr0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc2
  have hn2_2 : (2 * env "m") + 3 ≠ 0 := by
    have h := hc2
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr0 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl3] at h hn2_0 hn2_1 hn2_2 hda ⊢
    try tauto
  · simp only [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) *
        (((env "b" * env "c") + (((2 * env "a") * env "d") * (env "m" + 1))) +
        (((((-1) * env "b") * env "d") * ((2 * env "m") + 3)) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result) =
            fun w => ((((2 * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b") ^ 2 * env "f") * ((2 * env "m") + 3)))⁻¹) +
            (1 * (((env "b") ^ 3 * ((2 * env "m") + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl3,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body =
        ((Complex.cos ((env "e" + (env "f" * t)))) ^ 2 *
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((2 *
        ((env "b" * env "c") +
        (((-1) * env "a") *
        env "d"))))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdzm (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "b") ^ 2 * env "f") * ((2 * env "m") + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn2_2c : (2 * ((m : ℤ) : ℂ)) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-2*env "a"*env "b"^2*env "d" - env "b"^3*env "c" -
          3*env "b"^3*env "d"*S) * hP +
          (2*env "a"*env "d" + env "b"*env "c" + 3*env "b"*env "d"*S) * hr0
    · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m, e2m]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-2*env "a"^2*env "b"^2*env "d"*env "f"*Pm*((m : ℤ) : ℂ) -
          2*env "a"^2*env "b"^2*env "d"*env "f"*Pm - env "a"*env "b"^3*env "c"*env "f"*Pm -
          4*env "a"*env "b"^3*env "d"*env "f"*Pm*S*((m : ℤ) : ℂ) -
          5*env "a"*env "b"^3*env "d"*env "f"*Pm*S - env "b"^4*env "c"*env "f"*Pm*S -
          2*env "b"^4*env "d"*env "f"*Pm*S^2*((m : ℤ) : ℂ) - 3*env "b"^4*env "d"*env "f"*Pm*S^2) *
          hP + (2*env "a"^2*env "d"*env "f"*Pm*((m : ℤ) : ℂ) + 2*env "a"^2*env "d"*env "f"*Pm +
          env "a"*env "b"*env "c"*env "f"*Pm +
          4*env "a"*env "b"*env "d"*env "f"*Pm*S*((m : ℤ) : ℂ) +
          5*env "a"*env "b"*env "d"*env "f"*Pm*S + env "b"^2*env "c"*env "f"*Pm*S +
          2*env "b"^2*env "d"*env "f"*Pm*S^2*((m : ℤ) : ℂ) + 3*env "b"^2*env "d"*env "f"*Pm*S^2) *
          hr0

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus

/-- `rubi4122r18` with the condition `f ≠ 0`. -/
def rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction with
    id := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #18: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.body
        rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.result
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, ho1, hl1, hn1, hi1, hi2, hi3, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W5 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : 2 * n + p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #20: raising `m` by 1. -/
theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.body
        rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.result
      rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hk1, hn2, hk2, hk3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have q1 : m * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : n * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q3 : n * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  linear_combination
    (W3 * W4 * W5 * b * (a * d * n + b * c * m + b * d * m * sn1 + b * d * n * sn1)) * hsc5 -
      W3 * W4 * W5 * (c + d * sn1) * q1 + W3 * W4 * W5 * (c - d * sn1) * q2 +
      W3 * W4 * W5 * (2 * a * sn1 + b * sn1 ^ 2 + b) * q3

theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4122r24` with the condition `f ≠ 0`. -/
def rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction with
    id := rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #24: rewriting as another integral. -/
theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
        rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result
      rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #14: lowering `m` by 1. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.body
        rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.result
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hk1, he2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have q1 : n * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : n * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : m + n + p = w1 at *
  field_simp
  subst hw1 hz2 hz3
  have q3 : (m + -1) * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  linear_combination
    (-W3 * W4 * W5 * b * (a * d * n + b * c * m - b * c + b * d * m * sn1 + b * d * n * sn1 -
      b * d * sn1)) * hsc5 - W3 * W4 * W5 * (c - d * sn1) * q1 -
      W3 * W4 * W5 * (2 * a * sn1 + b * sn1 ^ 2 + b) * q2 + W3 * W4 * W5 * (c + d * sn1) * q3

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #1: substituting `b sin (e + f x)`. -/
theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions
      rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body
      rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals
        rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb, hf⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have e1 : c + d * b⁻¹ * (b * I.sin (e + f * t)) = c + d * I.sin (e + f * t) := by field_simp
  have h0 : P.powDefined (a + 1 * (b * I.sin (e + f * t))) m := by
    simpa using hb1.self_of_nhds
  refine ⟨⟨by simpa using K.defined_affine_nhds h0, Or.inl hb,
      K.defined_affine_nhds (e1 ▸ hb2.self_of_nhds)⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  rw [e1] at h1
  exact ((h1.comp t ((Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t).const_mul b)).const_mul _).congr_deriv (by
    field_simp)

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.2 #6: splitting into two integrals. -/
theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  clear trig
  field_simp
  subst hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #16: closed form. -/
theorem rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.conditions
      rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.body
      rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb3.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (c + d * I.sin (e + f * t)) n = W
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  generalize hz3 : c + d * sn = z3 at *
  clear trig
  generalize hw1 : m + -n = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2 hz3
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20 hb30
    grind
  · field_simp
    subst hw1 hz1 hz2 hz3
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20 hb30
    grind

theorem rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_real : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_complex : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #23: raising `p` by 2 and lowering `m` by 1. -/
theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
      rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #25: raising `m` by 2. -/
theorem rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.body
      rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have hb1 := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 3 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 3 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hg2 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hg2 hb10
    grind

theorem rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.x rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.conditions rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.body rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.result
      rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.integrals rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_odd_int_eq_parameter K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), 1, hr0, h0b, one_ne_zero, by
      rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = ((env "b") ^ (2 * jp + 1 : ℤ))⁻¹ * (env "b") ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.monomial (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.mul (.div_factor_right (.mul_power_left (m := "p") K vcos hp (.shift_exponent (m := "m") (z := jp) K
      (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, ((ConstantValue.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩
      (show (env "m" + ((env "p" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 :
      ℤ) : 𝕜))) = env "m" + ((jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by
      decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (.of_equalValues (.pow (.of_value ⟨trivial,
      ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by decide)) h0b) _ (.update (x := "x")
      (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" + ((env "d" * P.pow (env "b") ((-1 : ℤ) :
      𝕜)) * (env "b" * I.sin u))) = (env "c" + (env "d" * I.sin u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.sin w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution .complex :=
  rubi04_01_02_02Rule004CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.x rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.conditions rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.body rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.result
      rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.integrals rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_odd_int_eq_parameter K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    refine ⟨trivial, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = (env "b" ^ (2 * jp + 1 : ℤ))⁻¹ * env "b" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.monomial 0 2 2 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.mul_power_left (m := "p") K vcos hp (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.of_equalValues (.pow
      (.of_value ⟨trivial, ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by decide)) h0b) _
      (.update (x := "x") (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" + ((env "d" * P.pow
      (env "b") ((-1 : ℤ) : 𝕜)) * (env "b" * I.sin u))) = (env "c" + (env "d" * I.sin u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.sin w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K (.sub_square_var K hy (S.square (m := "b") K (by decide)) q1) (.half K (.add
      (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution .complex :=
  rubi04_01_02_02Rule005CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, -, -, H1, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 + 1) (r :=
      P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) * (g * I.cos
      (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (-1) * 2 * m + 2 * (k1 : 𝕜) + 1 + 1 + -1)
      (r := P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12⟩, mul_ne_zero (mul_ne_zero (H3) (H2))
      (H1)⟩, mul_ne_zero (H9) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) * b ^ 2 *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x))) / ((m - n - (k1 : 𝕜) - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x)))) / ((m - n - (k1 : 𝕜) - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  rw [show m - n - (k1 : 𝕜) - 1 = (-1 / 2) * (2 * n + ((-1) * 2 * m + 2 *
      (k1 : 𝕜) + 1) + 1) by ring]
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (g * X1) ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : 2 * n + ((-1) * 2 * m + 2 * (k1 : 𝕜) + 1) + 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n - p + (k1 : 𝕜) - 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n - p + (k1 : 𝕜) - 1 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H11, hp5.1⟩, H13⟩, ⟨⟨⟨⟨hp1.1, H12⟩, H13⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H5)
      (H3)) (H2)) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * P.pow (g * I.cos (e + f * x)) p * b ^ 2 *
      (2 * a * n + a * p - a * (k1 : 𝕜) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (k1 : 𝕜) + 1))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * P.pow (g * I.cos (e + f * x)) p *
      (2 * a * n + a * p - a * (k1 : 𝕜) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x)))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (k1 : 𝕜) + 1))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n + p - 2 * (k1 : 𝕜) + 1 = -1 * (2 * (-n - p + (k1 : 𝕜) - 1) + p + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (a + b * X2) (-n - p + (k1 : 𝕜) - 1) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : 2 * (-n - p + (k1 : 𝕜) - 1) + p + 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, Hg1, H1, -, ⟨k1, hi1⟩, ⟨k2, hi2⟩, ⟨k3, hi3⟩, H2, H3, H4, H5, H6, H7, H8, H9⟩ :=
      hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi3
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k3 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k3 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k3 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r :=
      P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (-(a * d) / b + d * I.sin
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩,
      H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos (e + f * x))
      ((k3 : 𝕜) / 2) * b ^ 2 * (a * (k1 : 𝕜) - a * (k2 : 𝕜) - 2 * a - b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x) * (k2 : 𝕜) + 2 * b * I.sin (e + f * x)))) / ((a - b * I.sin
      (e + f * x)) * ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜)) * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2) *
      (a * (k1 : 𝕜) - a * (k2 : 𝕜) - 2 * a - b * I.sin (e + f * x) * (k1 : 𝕜) - b * I.sin
      (e + f * x) * (k2 : 𝕜) + 2 * b * I.sin (e + f * x))) / ((a - b * I.sin (e + f * x)) *
      ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜)) * (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜) = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 +
      (k3 : 𝕜) / 2) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k3 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize P.pow (-(a * d) / b + d * X2) ((k2 : 𝕜) / 2) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + (k3 : 𝕜) / 2 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.conditions rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.body rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.result rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain rfl : p = 1 - 2 * m := by linear_combination hq3
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1) (r := P.pow (g * I.cos
      (e + f * x)) (1 - 2 * m) * (g * I.cos (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) (1 - 2 * m)) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H13⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) (1 - 2 * m) * b ^ 2 *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x))) / ((m - n - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) (1 - 2 * m) *
      (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin (e + f * x) + b * I.sin
      (e + f * x)))) / ((m - n - 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  rw [show m - n - 1 = m + -1 * n + -1 * 1 by ring]
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (g * X1) (1 - 2 * m) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : m + -1 * n + -1 * 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_real : rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_complex : rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .complex :=
    (rubi04_01_02_02Rule012CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.conditions rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.body rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.result rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hw1 : c ≠ 0 := fun h => mul_ne_zero (mul_ne_zero H4 H7) H6 (by
      linear_combination hq2 - b * (m + p + 1) * h)
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H5) (hw1)
  obtain rfl : p = (-(a * d * m) - b * c * m - b * c) / (b * c) := (eq_div_iff (hn1)).2
      (by linear_combination hq2)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (-(a * d * m) - b * c * m - b * c) /
      (b * c) + 1) (r := P.pow (g * I.cos (e + f * x)) ((-(a * d * m) - b * c * m - b * c) /
      (b * c)) * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (-(a * d * m) - b * c * m - b * c) /
      (b * c) + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) ((-(a * d * m) - b * c * m - b * c) /
      (b * c))) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : f * g * (m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1) ≠ 0 := by
    rw [show f * g * (m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1) =
        ((-1) * a * d * f * g * m) / (b * c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H4)) (H7)) (H2)) (H1)) (H6)) (mul_ne_zero (H5) (hw1))
  refine ⟨⟨⟨hp1.1, H9⟩, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      ((-(a * d * m) - b * c * m - b * c) / (b * c)) * b ^ 2 * c) / (a * (a + b * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      ((-(a * d * m) - b * c * m - b * c) / (b * c)) * c)) / (a * (a + b * I.sin
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 ≠ 0 := by
    rw [show m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 = ((-1) * a * d * m) / (b * c) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H7)) (H6))
        (mul_ne_zero (H5) (hw1))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (g * X1) ((-(a * d * m) - b * c * m - b * c) / (b * c)) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + (-(a * d * m) - b * c * m - b * c) / (b * c) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_real : rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .real := (rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_complex : rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .complex :=
    (rubi04_01_02_02Rule022CosPowerTimesPowerOfLinearInSinTimesLinearInSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.body rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, hq1, ⟨k2, rfl⟩, -, -, Ho1, -, -, -, Ho2, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k1 + 1) = (I.cos (e + f * x) ^ k1) ^ 2 * I.cos (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + 1) (r := (I.cos
      (e + f * x) ^ k1) ^ 2 * I.cos (e + f * x)) (2 * k1 + 1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜)) (r := d ^ k2 * I.sin
      (e + f * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow])
  have hz2 : I.cos (e + f * x) ^ (2 * k1 - 1) = (I.cos (e + f * x) ^ k1) ^ 2 * (I.cos
      (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + 1 + -1 * 2) (r := (I.cos
      (e + f * x) ^ k1) ^ 2 * (I.cos (e + f * x))⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (k2 + 1) = d ^ k2 * d := zpow_eq_of_exponent_shift (n := k2) H3 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.sin (e + f * x) ^ (k2 + 1) = I.sin (e + f * x) ^ k2 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) + 1) (r := d ^ k2 * d * (I.sin
      (e + f * x) ^ k2 * I.sin (e + f * x))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, hp2.1⟩, hp3.1, hp4.1⟩, ⟨H5, mul_ne_zero (H6) (H3)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2 * I.sin (e + f * x) ^ k2)) /
      (I.cos (e + f * x) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2 * I.sin (e + f * x) ^ k2 * I.sin
      (e + f * x))) / (a * b * I.cos (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_02Rule003CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.body rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, hp2.1⟩, ⟨H6, mul_ne_zero (H7) (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * P.pow (d * I.sin (e + f * x)) n)) /
      (I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * P.pow (d * I.sin
      (e + f * x)) n * I.sin (e + f * x))) / (a * b * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x)))) hq1 ?_
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.conditions rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.body
        rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.result rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin
      (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, hp2.1⟩, ⟨H6, mul_ne_zero (H7) (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * P.pow (d * I.sin (e + f * x)) n)) /
      (I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) p * P.pow (d * I.sin
      (e + f * x)) n * I.sin (e + f * x))) / (a * b * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x)))) hq1 ?_
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_02_02Rule007CosPowerTimesSinPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "c" = c,
      env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.sin (e + f * x)) n)
  have key0 : a + b * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (c + d * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.sin (e + f * x)) ^ (-k1) = ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.sin (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.sin (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * (a - b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.cos (e + f * x)), ← zpow_mul
            (a - b * I.sin (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have hz4 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz4])
  have hz5 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz5)
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz2, hz5]
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (-k1) = ((-1 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H8 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (-(a * d) / b + d * I.sin (e + f * x)) ^ (-k1) = ((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ *
      ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ * b ^ k1 := by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
        (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow,
          ← zpow_mul b, show (-1 : ℤ) * (-k1) = k1 by ring, hz6, hz7, hz3]
  have hp6 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ *
      ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ * b ^ k1)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨hp2.1, hp3.1⟩, hp4.1, pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (a - b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize (a - b * X2) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k1 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize b ^ k1 = X10 at *
  generalize g ^ k1 = X11 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_complex_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_complex : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_real : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_complex_integer_exponents : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0))]
    (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm, rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h3 := h (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_complex : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0))]
    (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm, rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h3 := h (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_real : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0))]
    (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm, rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h3 := h (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm_holds_real_integer_exponents : rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int 0))]
    (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm, rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h3 := h (.ne (.var "m") (.var "n")) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      have h8 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.int (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h8 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.int (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h8 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule024CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction, rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.gt (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents
