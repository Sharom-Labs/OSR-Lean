module

public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To042
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.ReductionFormula
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Sine
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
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
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 12731
  description := "RUBI 4.1.4.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):13" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.conditions rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.body rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result) (rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := hasDerivAt_linear_in_sine_power_primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := ((((env "a")*(env "A"))+((-1*(env "b"))*(env "B")))+((env "a")*(env "C")))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
    rw [real_zpow_add_one_of_neg_imp_ne_zero hu]
    rw [power_derivative_mul_one_sub_sq_eq_of_sq_eq_sq km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "A") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13013
  description := "RUBI 4.1.4.2 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):14" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) (rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := hasDerivAt_linear_in_sine_power_primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := (env "a")*((env "A")+(env "C"))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
    rw [real_zpow_add_one_of_neg_imp_ne_zero hu]
    rw [power_derivative_mul_one_sub_sq_eq_of_sq_eq_sq km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 13103
  description := "RUBI 4.1.4.2 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):19" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#19"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.conditions rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.body rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result) (rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := hasDerivAt_linear_in_sine_power_primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(((((env "c")^2)*(env "C"))+(((-1*(env "B"))*(env "c"))*(env "d")))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (real_zpow_add_one_of_neg_imp_ne_zero (x := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (m := km-1) (by omega))
    rw [hpred, real_zpow_add_one_of_neg_imp_ne_zero hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 12871
  description := "RUBI 4.1.4.2 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):20" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#20"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) (rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := hasDerivAt_linear_in_sine_power_primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*((((env "c")^2)*(env "C"))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (real_zpow_add_one_of_neg_imp_ne_zero (x := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (m := km-1) (by omega))
    rw [hpred, real_zpow_add_one_of_neg_imp_ne_zero hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13012
  description := "RUBI 4.1.4.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#1"

/-- integration.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13102
  description := "RUBI 4.1.4.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):2" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#2"

/-- integration.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1)))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12870
  description := "RUBI 4.1.4.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#3"

/-- integration.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12639
  description := "RUBI 4.1.4.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):4" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#4"

/-- integration.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.var "B") (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")) (.app2 .add (.app2 .mul (.int 3) (.var "m")) (.app2 .mul (.int (-1)) (.var "n")))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 18652
  description := "RUBI 4.1.4.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#7"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "C" * (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Real.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "C" * (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Complex.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
            (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Real.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
            (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Complex.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℝ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℝ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℝ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℝ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℝ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℝ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℂ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℂ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℂ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℂ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℂ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℂ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        (((env "a" * env "C") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((env "A" * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((env "b" * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((1 * ((((env "b") ^ 2 * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℝ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℝ) -
        env "A"*env "b"^4*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℝ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℝ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        (((env "a" * env "C") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((env "A" * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((env "b" * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((1 * ((((env "b") ^ 2 * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℂ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℂ) -
        env "A"*env "b"^4*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℂ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℂ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hn4_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_3 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_4 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_1 (by linear_combination (1) * hzb)
  have hdd : env "d" ≠ 0 := by
    intro hzd
    have hmono : env "b"*env "c" = 0 := by linear_combination (1) * hr0 - (env "a") * hzd
    simp [hn4_1, hn4_2] at hmono
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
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
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1,
        Toolkit.intValue_real_neg_one] at h hn4_1 hn4_2 hn4_3 hn4_4 hda hdd ⊢
    tauto
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((((env "A" *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (((2 * env "m") + env "n") + 2)))) +
        (((((-1) * env "B") * env "c") * env "d") * ((env "m" + ((-1) * env "n")) + (-1)))) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * env "m") + (((-1) * (env "d") ^ 2) * (env "n" + 1))))) +
        ((env "d" *
        ((((env "A" * env "c") + (env "B" * env "d")) * ((env "m" + env "n") + 2)) +
        ((((-1) * env "c") * env "C") * ((3 * env "m") + ((-1) * env "n"))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => (((((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
            (env "a" * env "C")) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹) +
            ((-1) * (((((2 * env "b") * env "c") * env "d") * ((2 * env "m") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
        (env "a" *
        env "C")))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn4_4c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_4
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "d"^2 - env "B"*env "b"^2*env "d"^2 +
            env "C"*env "a"*env "b"*env "d"^2) * hP +
            (-env "A"*env "a"*env "c" - 2*env "A"*env "a"*env "d"*S - env "A"*env "b"*env "c"*S -
            2*env "A"*env "b"*env "d"*S^2 - env "A"*env "b"*env "d" - env "B"*env "a"*env "d" -
            2*env "B"*env "b"*env "d"*S - env "C"*env "a"*env "d"*S -
            2*env "C"*env "b"*env "d"*S^2) * hr0 +
            (env "A"*env "c"*env "d" + 2*env "A"*env "d"^2*S + env "B"*env "d"^2 +
            env "C"*env "d"^2*S) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk -
            env "B"*env "b"^2*env "d"^3*Pk*S*((k : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^3*Pk*S +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S) * hP +
            (-env "A"*env "a"*env "c"^2*Pk - env "A"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            3*env "A"*env "a"*env "c"*env "d"*Pk*S -
            env "A"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "A"*env "a"*env "d"^2*Pk*S^2 -
            env "A"*env "b"*env "c"^2*Pk*S - env "A"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*Pk*S^2 - env "A"*env "b"*env "c"*env "d"*Pk -
            env "A"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"^2*Pk*S^3 -
            env "A"*env "b"*env "d"^2*Pk*S - env "B"*env "a"*env "c"*env "d"*Pk*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "c"*env "d"*Pk - env "B"*env "a"*env "d"^2*Pk*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "d"^2*Pk*S - env "B"*env "b"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*Pk*S -
            env "B"*env "b"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"^2*Pk*S^2 -
            env "C"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "c"*env "d"*Pk*S - env "C"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "d"^2*Pk*S^2 -
            env "C"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*Pk*S^2 -
            env "C"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"^2*Pk*S^3) *
            hr0 + (env "A"*env "c"^2*env "d"*Pk + env "A"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            3*env "A"*env "c"*env "d"^2*Pk*S + env "A"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*Pk*S^2 + env "B"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "B"*env "c"*env "d"^2*Pk + env "B"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*Pk*S + env "C"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "c"*env "d"^2*Pk*S + env "C"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*Pk*S^2) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "A"*env "a"^2*env "d"^2*Pm +
            env "A"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S - env "B"*env "a"*env "b"*env "d"^2*Pm -
            env "B"*env "b"^2*env "c"*env "d"*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^2*Pm*S*((m : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^2*Pm*S +
            env "C"*env "a"^2*env "d"^2*Pm +
            env "C"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S) * hP +
            (-2*env "A"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) - 2*env "A"*env "a"*env "c"*Pm*S -
            2*env "A"*env "a"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 4*env "A"*env "a"*env "d"*Pm*S^2 -
            2*env "A"*env "a"*env "d"*Pm*((m : ℤ) : ℝ) - env "A"*env "a"*env "d"*Pm -
            env "A"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm*S^2 -
            env "A"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm -
            env "A"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"*Pm*S^3 -
            3*env "A"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "A"*env "b"*env "d"*Pm*S -
            2*env "B"*env "a"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "B"*env "a"*env "d"*Pm*S -
            2*env "B"*env "b"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"*Pm*S^2 -
            env "B"*env "b"*env "d"*Pm + 2*env "C"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"*Pm*S^2 + env "C"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"*Pm*S^3 +
            env "C"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "C"*env "b"*env "d"*Pm*S) * hr0 +
            (-env "A"*env "c"^2*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^2*Pm +
            env "A"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "A"*env "c"*env "d"*Pm*S +
            2*env "A"*env "d"^2*Pm*S^2*((m : ℤ) : ℝ) + 2*env "A"*env "d"^2*Pm*S^2 +
            env "B"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) - env "B"*env "c"*env "d"*Pm +
            env "B"*env "d"^2*Pm*S*((m : ℤ) : ℝ) + env "B"*env "d"^2*Pm*S +
            env "C"*env "c"^2*Pm*((m : ℤ) : ℝ) + env "C"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"*env "d"*Pm*S + env "C"*env "d"^2*Pm*S^2) * hr1
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2 -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2) * hP +
            (-2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            4*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            6*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            4*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2 -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2 -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3 -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S +
            2*env "C"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2) * hr0 +
            (-env "A"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^3*env "f"*Pk*Pm -
            env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            3*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2 +
            env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3 -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm +
            2*env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2 + env "C"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            env "C"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hn4_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_3 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_4 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_1 (by linear_combination (1) * hzb)
  have hdd : env "d" ≠ 0 := by
    intro hzd
    have hmono : env "b"*env "c" = 0 := by linear_combination (1) * hr0 - (env "a") * hzd
    simp [hn4_1, hn4_2] at hmono
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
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
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1,
        Toolkit.intValue_complex_neg_one] at h hn4_1 hn4_2 hn4_3 hn4_4 hda hdd ⊢
    tauto
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((((env "A" *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (((2 * env "m") + env "n") + 2)))) +
        (((((-1) * env "B") * env "c") * env "d") * ((env "m" + ((-1) * env "n")) + (-1)))) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * env "m") + (((-1) * (env "d") ^ 2) * (env "n" + 1))))) +
        ((env "d" *
        ((((env "A" * env "c") + (env "B" * env "d")) * ((env "m" + env "n") + 2)) +
        ((((-1) * env "c") * env "C") * ((3 * env "m") + ((-1) * env "n"))))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => (((((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
            (env "a" * env "C")) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹) +
            ((-1) * (((((2 * env "b") * env "c") * env "d") * ((2 * env "m") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
        (env "a" *
        env "C")))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn4_4c : (2 * ((m : ℤ) : ℂ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_4
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "d"^2 - env "B"*env "b"^2*env "d"^2 +
            env "C"*env "a"*env "b"*env "d"^2) * hP +
            (-env "A"*env "a"*env "c" - 2*env "A"*env "a"*env "d"*S - env "A"*env "b"*env "c"*S -
            2*env "A"*env "b"*env "d"*S^2 - env "A"*env "b"*env "d" - env "B"*env "a"*env "d" -
            2*env "B"*env "b"*env "d"*S - env "C"*env "a"*env "d"*S -
            2*env "C"*env "b"*env "d"*S^2) * hr0 +
            (env "A"*env "c"*env "d" + 2*env "A"*env "d"^2*S + env "B"*env "d"^2 +
            env "C"*env "d"^2*S) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk -
            env "B"*env "b"^2*env "d"^3*Pk*S*((k : ℤ) : ℂ) - env "B"*env "b"^2*env "d"^3*Pk*S +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S) * hP +
            (-env "A"*env "a"*env "c"^2*Pk - env "A"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            3*env "A"*env "a"*env "c"*env "d"*Pk*S -
            env "A"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) - 2*env "A"*env "a"*env "d"^2*Pk*S^2 -
            env "A"*env "b"*env "c"^2*Pk*S - env "A"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℂ) -
            3*env "A"*env "b"*env "c"*env "d"*Pk*S^2 - env "A"*env "b"*env "c"*env "d"*Pk -
            env "A"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℂ) - 2*env "A"*env "b"*env "d"^2*Pk*S^3 -
            env "A"*env "b"*env "d"^2*Pk*S - env "B"*env "a"*env "c"*env "d"*Pk*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "c"*env "d"*Pk - env "B"*env "a"*env "d"^2*Pk*S*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "d"^2*Pk*S - env "B"*env "b"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*Pk*S -
            env "B"*env "b"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) - 2*env "B"*env "b"*env "d"^2*Pk*S^2 -
            env "C"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            env "C"*env "a"*env "c"*env "d"*Pk*S - env "C"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) -
            env "C"*env "a"*env "d"^2*Pk*S^2 -
            env "C"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℂ) -
            2*env "C"*env "b"*env "c"*env "d"*Pk*S^2 -
            env "C"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℂ) - 2*env "C"*env "b"*env "d"^2*Pk*S^3) *
            hr0 + (env "A"*env "c"^2*env "d"*Pk + env "A"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℂ) +
            3*env "A"*env "c"*env "d"^2*Pk*S + env "A"*env "d"^3*Pk*S^2*((k : ℤ) : ℂ) +
            2*env "A"*env "d"^3*Pk*S^2 + env "B"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "B"*env "c"*env "d"^2*Pk + env "B"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "B"*env "d"^3*Pk*S + env "C"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℂ) +
            env "C"*env "c"*env "d"^2*Pk*S + env "C"*env "d"^3*Pk*S^2*((k : ℤ) : ℂ) +
            env "C"*env "d"^3*Pk*S^2) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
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
        simp only [e0m, e1m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "A"*env "a"^2*env "d"^2*Pm +
            env "A"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S - env "B"*env "a"*env "b"*env "d"^2*Pm -
            env "B"*env "b"^2*env "c"*env "d"*Pm*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^2*Pm*S*((m : ℤ) : ℂ) - env "B"*env "b"^2*env "d"^2*Pm*S +
            env "C"*env "a"^2*env "d"^2*Pm +
            env "C"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S) * hP +
            (-2*env "A"*env "a"*env "c"*Pm*S*((m : ℤ) : ℂ) - 2*env "A"*env "a"*env "c"*Pm*S -
            2*env "A"*env "a"*env "d"*Pm*S^2*((m : ℤ) : ℂ) - 4*env "A"*env "a"*env "d"*Pm*S^2 -
            2*env "A"*env "a"*env "d"*Pm*((m : ℤ) : ℂ) - env "A"*env "a"*env "d"*Pm -
            env "A"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℂ) - env "A"*env "b"*env "c"*Pm*S^2 -
            env "A"*env "b"*env "c"*Pm*((m : ℤ) : ℂ) - env "A"*env "b"*env "c"*Pm -
            env "A"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℂ) - 2*env "A"*env "b"*env "d"*Pm*S^3 -
            3*env "A"*env "b"*env "d"*Pm*S*((m : ℤ) : ℂ) - 3*env "A"*env "b"*env "d"*Pm*S -
            2*env "B"*env "a"*env "d"*Pm*S*((m : ℤ) : ℂ) - 3*env "B"*env "a"*env "d"*Pm*S -
            2*env "B"*env "b"*env "d"*Pm*S^2*((m : ℤ) : ℂ) - 2*env "B"*env "b"*env "d"*Pm*S^2 -
            env "B"*env "b"*env "d"*Pm + 2*env "C"*env "a"*env "c"*Pm*S*((m : ℤ) : ℂ) -
            3*env "C"*env "a"*env "d"*Pm*S^2 + env "C"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "b"*env "c"*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℂ) - 2*env "C"*env "b"*env "d"*Pm*S^3 +
            env "C"*env "b"*env "d"*Pm*S*((m : ℤ) : ℂ) - env "C"*env "b"*env "d"*Pm*S) * hr0 +
            (-env "A"*env "c"^2*Pm*((m : ℤ) : ℂ) - env "A"*env "c"^2*Pm +
            env "A"*env "c"*env "d"*Pm*S*((m : ℤ) : ℂ) - env "A"*env "c"*env "d"*Pm*S +
            2*env "A"*env "d"^2*Pm*S^2*((m : ℤ) : ℂ) + 2*env "A"*env "d"^2*Pm*S^2 +
            env "B"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) - env "B"*env "c"*env "d"*Pm +
            env "B"*env "d"^2*Pm*S*((m : ℤ) : ℂ) + env "B"*env "d"^2*Pm*S +
            env "C"*env "c"^2*Pm*((m : ℤ) : ℂ) + env "C"*env "c"*env "d"*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "c"*env "d"*Pm*S + env "C"*env "d"^2*Pm*S^2) * hr1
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
        simp only [e0m, e1m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2 -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2) * hP +
            (-2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            4*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            6*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            4*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2 -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            3*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℂ) -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℂ) -
            2*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2 -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            3*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3 -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S +
            2*env "C"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            3*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℂ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℂ) -
            2*env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2) * hr0 +
            (-env "A"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "A"*env "c"^3*env "f"*Pk*Pm -
            env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            3*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2 +
            env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3 -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm +
            2*env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2 + env "C"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            env "C"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3) * hr1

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

/-- 4.1.4.2 #1: raising `m` by 1. -/
theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions
      rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
      rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #2: raising `m` by 1. -/
theorem rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.conditions
      rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.body
      rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.result rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_complex : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #3: raising `m` by 1. -/
theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #4: raising `m` by 1. -/
theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions
      rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
      rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #5: rewriting as another integral. -/
theorem rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.conditions
      rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body
      rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn4, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hb10
  grind

theorem rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body
    rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1,
        Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        ((env "b" *
        (((env "B" * env "c") * (env "m" + 3)) +
        (env "d" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        ((((-1) * env "b") * ((env "c" * env "C") + (env "B" * env "d"))) * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.result) =
            fun w => (((((((-1) * env "C") * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            Real.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

theorem rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body
    rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        ((env "b" *
        (((env "B" * env "c") * (env "m" + 3)) +
        (env "d" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        ((((-1) * env "b") * ((env "c" * env "C") + (env "B" * env "d"))) * (env "m" + 3)))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.result) =
            fun w => (((((((-1) * env "C") * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            Complex.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℂ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℂ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

/-- 4.1.4.2 #6: rewriting as another integral. -/
theorem rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn4, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hb10
  grind

theorem rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body
    rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1,
        Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        (((env "b" * env "d") * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        (((((-1) * env "b") * env "c") * env "C") * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.result) =
            fun w => (((((((-1) * env "C") * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            Real.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

theorem rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body
    rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        (((env "b" * env "d") * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        (((((-1) * env "b") * env "c") * env "C") * (env "m" + 3)))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.result) =
            fun w => (((((((-1) * env "C") * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            Complex.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℂ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℂ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

/-- 4.1.4.2 #7: raising `m` by 1. -/
theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions
      rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
      rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #11: rewriting as another integral. -/
theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions
      rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body
      rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : m * C * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  linear_combination (-C*U*V*b*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn + b*d*sn)) * hsc +
    (U*V*(c + d*sn)) * q1 + (-U*V*sn*(a + b*sn)) * q2

theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #11 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions ++ []) rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result
      rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real

theorem rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex

end

/-- 4.1.4.2 #12: rewriting as another integral. -/
theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : m * C * (b * c + a * d) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  linear_combination (-C*U*V*b*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn + b*d*sn)) * hsc +
    (U*V*(c + d*sn)) * q1 + (-U*V*sn*(a + b*sn)) * q2

theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #12 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ []) rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result
      rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real

theorem rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex

end

/-- 4.1.4.2 #13: raising `m` by 1. -/
theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.conditions
      rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.body
      rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #14: raising `m` by 1. -/
theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions
      rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
      rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #15: raising `n` by 1. -/
theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * (c ^ 2 * C + -(B * c * d) + A * d ^ 2) * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  linear_combination (-U*V*b*(A*d^2 - B*c*d + C*c^2)*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn +
    b*d*sn)) * hsc + (U*V*(c + d*sn)) * q1

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #15 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions ++ []) rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result
      rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real

theorem rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex

end

/-- 4.1.4.2 #16: raising `n` by 1. -/
theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * A * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : m * c * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  linear_combination (-U*V*b*(A*d^2 + C*c^2)*(a*d*n + a*d + b*c*m + b*d*m*sn + b*d*n*sn +
    b*d*sn)) * hsc + (U*V*d^2*(c + d*sn)) * q1 + (C*U*V*c*(c + d*sn)) * q2

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #16 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ []) rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result
      rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real

theorem rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex

end

/-- 4.1.4.2 #17: rewriting as another integral. -/
theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions
      rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body
      rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hn4, hn5, hn6, hk2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #17 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions ++ []) rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.body rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.result
      rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real

theorem rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex

end

/-- 4.1.4.2 #18: rewriting as another integral. -/
theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.4.2 #18 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ []) rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result
      rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_sin_linear_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real

theorem rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex :=
  rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex

end

/-- 4.1.4.2 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.conditions
      rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.body
      rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #20: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions
      rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
      rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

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

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.conditions rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.body
        rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H10⟩, ⟨⟨⟨H9, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a - B * b + C * a) * (a * m - a * n - a - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x) - b * I.sin (e + f * x))) / (2 * a * (2 * m + 1) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 + B * a * b * m - B * a * b * n - B *
      a * b - B * b ^ 2 * m * I.sin (e + f * x) - B * b ^ 2 * n * I.sin
      (e + f * x) - B * b ^ 2 * I.sin (e + f * x) - C * a ^ 2 * m + C * a * b * m * I.sin
      (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy_holds_real : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.body rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.result rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.conditions rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.body
        rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.result rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy_holds_real : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate : CalculusRule := {rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction with
  id := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))
      (.int 0)]}

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.conditions rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.body
        rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.result rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H12⟩, ⟨⟨⟨H11, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H10)⟩, mul_ne_zero
      (H6) (H10)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule021TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule := {rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))
      (.int 0)]}

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
        rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6)
      (H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule025ThreeTrigPowersExpansion.conditions rubi04_01_04_02Rule025ThreeTrigPowersExpansion.body rubi04_01_04_02Rule025ThreeTrigPowersExpansion.result rubi04_01_04_02Rule025ThreeTrigPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule025ThreeTrigPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H11 ⊢
  have hn1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  refine ⟨⟨⟨hr1, H10, hn1⟩, ⟨Or.inr hp1.1, H10⟩, H11⟩, ⟨pow_ne_zero _ (H7), pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * X1) + X2 ^ 2) + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_real : rubi04_01_04_02Rule025ThreeTrigPowersExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_complex : rubi04_01_04_02Rule025ThreeTrigPowersExpansion.HoldsForAllExponents .complex := rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.conditions rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.body rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.result rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b, env "d" = d at *
  have H6 := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have H7 : d ≠ 0 := fun h => L.ne_zero_of_root_ne_zero H9
    (fun h' => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H9, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨Or.inr hp1.1, H9⟩, H10⟩, ⟨mul_ne_zero (H6) (H7), H6⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.ne_zero_of_root_ne_zero H9 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  have hq : -a + X2 ^ 2 ≠ 0 := fun h => hc (by rw [h, zero_div])
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_real : rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_complex : rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.HoldsForAllExponents .complex := rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule024ThreeTrigPowersExpansion.conditions rubi04_01_04_02Rule024ThreeTrigPowersExpansion.body rubi04_01_04_02Rule024ThreeTrigPowersExpansion.result rubi04_01_04_02Rule024ThreeTrigPowersExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule024ThreeTrigPowersExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule024ThreeTrigPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H9 ⊢
  have H6 : d ≠ 0 := fun h => L.ne_zero_of_root_ne_zero H8
    (fun h' => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H8, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨Or.inr hp1.1, H8⟩, H9⟩, ⟨mul_ne_zero (H5) (H6), H5⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.ne_zero_of_root_ne_zero H8 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  have hq : -a + X2 ^ 2 ≠ 0 := fun h => hc (by rw [h, zero_div])
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real : rubi04_01_04_02Rule024ThreeTrigPowersExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_complex : rubi04_01_04_02Rule024ThreeTrigPowersExpansion.HoldsForAllExponents .complex := rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_complex_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_complex : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_real : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_real_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting_holds_complex_integer_exponents : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting, rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting_holds_complex : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting, rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting_holds_real : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting, rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting_holds_real_integer_exponents : rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting, rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_real : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents

