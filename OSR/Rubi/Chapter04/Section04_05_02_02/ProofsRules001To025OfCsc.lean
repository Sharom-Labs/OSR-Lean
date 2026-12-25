module

public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body (rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents_second_proof : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.body (rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals[0]!).2 (rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals[1]!).2 (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[0]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[2]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[1]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*RealFunctions.csc (env "e") ≠ 0 := by
    by_cases h0 : env "f" = 0
    · refine Or.inr fun hz => g4.resolve_left (not_not_intro h0) ?_
      rw [h0, zero_mul, add_zero] at hsin
      simp only [RealFunctions.csc] at hz
      field_simp at hz
      linear_combination hz
    · exact Or.inl h0
  have pos := Toolkit.csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v)) t := by
      simp only [RealFunctions.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, eval, FieldInterpretation.real, im]
    generalize RealFunctions.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13771
  description := "RUBI 4.5.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:1" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#1"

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

set_option maxHeartbeats 1000000 in
theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.conditions rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : (env "m" + env "n") + 1 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hn3 : (2 * env "m") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_0 (by linear_combination (1) * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc] at h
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn3 hn4_0 hn4_1 hn4_2 hdb ⊢
    try tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result) =
            fun w => ((((env "b" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (k)) *
            (((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹) := by
      funext w
      simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k) := by
      simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr2
    have hn3c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3
    have hn4_2c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "b") * hP + (0) * hr0 + (0) * hr1 + (-env "a"*S - env "b") * hr2c
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ k =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 1) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 2) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_0 ?_
        linear_combination (-env "a"*env "b"*env "c"*Pk*S -
            env "a"*env "b"*env "d"*Pk*((k : ℤ) : ℝ) - env "a"*env "b"*env "d"*Pk) * hP +
            (-env "a"*Pk*S + env "b"*Pk*S^2*((k : ℤ) : ℝ) - env "b"*Pk*((k : ℤ) : ℝ) -
            env "b"*Pk) * hr0 + (-env "c"*Pk*S^2) * hr1 +
            (-env "b"^2*env "c"*Pk*S^2 + env "b"^2*env "c"*Pk) * hr2c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn3c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (-env "a"*env "b"*Pm*S - env "b"^2*Pm*((m : ℤ) : ℝ) - env "b"^2*Pm) *
            hP + (0) * hr0 + (-2*Pm*S^2*((m : ℤ) : ℝ) - Pm*S^2) * hr1 +
            (-2*env "a"*env "b"*Pm*S - env "b"^2*Pm*S^2 - env "b"^2*Pm) * hr2c
      · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ k =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 1) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 2) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn3c (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "b"*env "c"*env "f"*Pk*Pm*S^2 -
            env "a"*env "b"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "a"*env "b"*env "d"*env "f"*Pk*Pm*S -
            env "b"^2*env "c"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "b"^2*env "c"*env "f"*Pk*Pm*S -
            env "b"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "b"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "b"^2*env "d"*env "f"*Pk*Pm) * hP +
            (-2*env "a"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - 2*env "a"*env "f"*Pk*Pm*S^2 -
            env "b"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm*S^3 -
            env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm*S) * hr0 +
            (-2*env "c"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) - env "c"*env "f"*Pk*Pm*S^3 +
            env "d"*env "f"*Pk*Pm*S^2) * hr1 +
            (env "a"*env "b"*env "d"*env "f"*Pk*Pm*S^3 - env "a"*env "b"*env "d"*env "f"*Pk*Pm*S +
            env "b"^2*env "d"*env "f"*Pk*Pm*S^2 - env "b"^2*env "d"*env "f"*Pk*Pm) * hr2c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.2 #25: splitting into two integrals. -/
theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions
      rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result
      rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbf0 := fc.csc_ne _ hbf.self_of_nhds
  obtain ⟨hbga0, hbgb0⟩ :=
    hbg.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn UnaryOperation.csc (e + f * x)) 2 = 0 ∨ P.powDefined
    (I.root (a + b * I.fn UnaryOperation.csc (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (c + d * I.fn UnaryOperation.csc (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (g * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz9 : c + d * sn1⁻¹ = z9 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex :=
  rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting
  _root_.OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.2 #1: closed form. -/
theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.conditions
      rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body
      rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind

theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_complex : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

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

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H12, hr1⟩, H12, H11⟩, ⟨⟨H12, hr1⟩, H12, H11⟩, H12, H13⟩, ⟨H7, H7⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + -1) (r :=
      P.pow (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.fn .csc
      (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H12, H12, hp3.1⟩, H12, H13⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H12, H11⟩, H12,
      H13⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, mul_ne_zero (H3) (H1)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * b * (a ^ 2 - 2 * a * b * I.fn .csc
      (e + f * x) * n + a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) - a * b * I.fn .csc
      (e + f * x) - b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜))) / (a * (2 * n - 2 *
      (k1 : 𝕜) + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * P.pow
      (a + b * I.fn .csc (e + f * x)) (-n + (k1 : 𝕜) - 1) * I.fn .csc (e + f * x) *
      (2 * a * n - a * (k1 : 𝕜) + a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc
      (e + f * x)))) / (a * (2 * n - 2 * (k1 : 𝕜) + 1) * (a - b * I.fn .csc (e + f * x)) *
      (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  rw [show 2 * n - 2 * (k1 : 𝕜) + 1 = -1 * (2 * (-n + (k1 : 𝕜) - 1) + 1) by ring]
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n + (k1 : 𝕜) - 1) = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * (-n + (k1 : 𝕜) - 1) + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_02_02Rule002CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H12 (by push_cast; ring)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ k1 = (-1 : 𝕜) ^ k1 * d ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹ := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + 1 / 2)
      (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * ((-1 : 𝕜) ^ k1 * d ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹)) k1 H12
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ *
      (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * (a - b * I.fn .csc (e + f * x))⁻¹) *
      ((b ^ k1)⁻¹ * b) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + 1 / 2 + -1 * 1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 *
      ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b))) (k1 - 1) (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 *
      ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
        (e + f * x)) * b ^ (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
          mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 *
      ((-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc
      (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2)))
      (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * f * (2 * m + 1) ≠ 0 := by
    rw [show b * f * (2 * m + 1) = b * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn2)
  have hn4 : b * (2 * m + 1) ≠ 0 := by
    rw [show b * (2 * m + 1) = b * (2 * m + 1) by ring]
    exact mul_ne_zero (H3) (hn2)
  refine ⟨⟨⟨H11, H11, hp5.1⟩, H11, hp2.1⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H8)), H11, H10⟩, H11,
      hp2.1⟩, hn3⟩, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H8)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * a ^ 2 * I.root (-(a * d) / b + d * I.fn .csc
      (e + f * x)) 2 * (2 * a ^ 2 + 2 * a * b * I.fn .csc (e + f * x) * m - 2 * a * b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * m - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (b ^ k1 * b * (2 * m + 1) * (a + b * I.fn .csc (e + f * x)) *
      (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H8)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc (e + f * x) ^ 2 * I.root
      (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * (2 * a ^ 2 + 2 * a * b * I.fn .csc
      (e + f * x) * m - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * m - 2 * b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc (e + f * x) ^ 2))) / (b ^ k1 * b *
      (2 * m + 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : 2 * m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (a - b * X1) ^ k1 = X6 at *
  generalize b ^ k1 = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : a - b * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_02_02Rule005CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 1)
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b)) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.fn .csc (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) *
      ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) *
      ((b ^ k1)⁻¹ * b ^ 2)) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9])
  have hp5 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * f * (2 * ((k2 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * f * (2 * ((k2 : 𝕜) / 2) + 1) = b * f * ((k2 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn2)
  have hn4 : b * (2 * ((k2 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * (2 * ((k2 : 𝕜) / 2) + 1) = b * ((k2 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (H3) (hn2)
  refine ⟨⟨⟨H10, H10, hp5.1⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H10, H9⟩, H10,
      hp2.1⟩, hn3⟩, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * a ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) * (k2 : 𝕜) + 2 * a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * (k2 : 𝕜)))) / (b ^ k1 * b * ((k2 : 𝕜) + 1) * (a + b * I.fn .csc
      (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc (e + f * x) ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) *
      (k2 : 𝕜) + 2 * a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 *
      (k1 : 𝕜) - b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k2 : 𝕜)))) / (b ^ k1 * b * ((k2 : 𝕜) + 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : 2 * ((k2 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  rw [show (k2 : 𝕜) + 1 = 2 * ((k2 : 𝕜) / 2) + 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize (a - b * X1) ^ k1 = X5 at *
  generalize b ^ k1 = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : a - b * X1 = D2 at *
  generalize eD3 : 2 * ((k2 : 𝕜) / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.conditions rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.body rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.result
        rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hn2 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 1)
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b)) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) *
      ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) *
      ((b ^ k1)⁻¹ * b ^ 2)) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : 2 * (k1 : 𝕜) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 - 1 ≠ 0)
  have hn4 : f * (2 * (k1 : 𝕜) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * (k1 : 𝕜) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H11)) (hn3)
  have hn5 : 2 * (k1 : 𝕜) + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H9, H9, hp2.1⟩, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H9, hp2.1⟩,
      ⟨H9, H10⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * b *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (b ^ k1 * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 *
      (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc
      (e + f * x) * (2 * a * (k1 : 𝕜) - a + 2 * b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x))) / (b ^ k1 * I.root (a + b * I.fn .csc
      (e + f * x)) 2 * (2 * (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc
      (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn6 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  rw [show 2 * (k1 : 𝕜) - 1 = 2 * (k1 : 𝕜) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize (-1 : 𝕜) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (a - b * X1) ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize I.root (a + b * X1) 2 = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  generalize eD1 : a - b * X1 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex :=
    rubi04_05_02_02Rule007CscTimesPowerOfLinearInCscOverSqrtOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  replace H10 := H10.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H10 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 H10
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H14 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne_zero H12 hn5)) (hn7)
  refine ⟨⟨⟨⟨H13, Or.inr hp1.1⟩, ⟨H13, H12⟩, (L.root_ne_zero H12 hn5)⟩, ⟨H13, Or.inr hp1.1⟩, ⟨⟨H13, H12⟩, H13⟩, hn8⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H12 hn5)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.body rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.result rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (hn7)
  refine ⟨⟨⟨H12, ⟨H12, H11⟩, (L.root_ne_zero H11 hn5)⟩, H12, ⟨⟨H12, H11⟩, H12⟩, hn8⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .real := rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_complex : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .complex := rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Toolkit

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.Holds .real := rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents_second_proof



end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_complex : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_real : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_real_integer_exponents : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real_integer_exponents

