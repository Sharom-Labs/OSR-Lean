module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.HalfAngleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_real_integer_exponents : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.Holds .real := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[0]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    have d2 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[1]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Real.cos_two_mul] at d2
      have eq := Real.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), Toolkit.RuleAppliesAt .real rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_complex_integer_exponents : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.Holds .complex := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, FieldInterpretation.complex] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[0]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    have d2 := hΦ _ (show rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals[1]! ∈ rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals by simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,Defined,eval,FieldInterpretation.complex]
    · norm_num [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion,eval,FieldInterpretation.complex,assignmentWithIntegralValues] at d1 d2 ⊢
      have af : 2 * env "e" + env "f" * t = 2 * (env "e" + env "f" * t * (1/2)) := by ring
      rw [af, Complex.cos_two_mul] at d2
      have eq := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t * (1/2))
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      cases hm : intValue? (env "m") with
      | none => simp [hm]
      | some m =>
        try simp only [hm]
        linear_combination (env "c" + env "d" * t) ^ m * eq

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), Toolkit.RuleAppliesAt .complex rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]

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

/-- integration.rubi04_01_10Rule020LinearTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13732
  description := "RUBI 4.1.10 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:20" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#20"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? ((((n:ℝ) + 2) + -1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have bound0 : n < -1 := by exact_mod_cast guard0
  have guard1 := hcs (rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  have hSin : n < 0 → env "b" ≠ 0 ∧ Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hProd := mul_ne_zero (hSin (by omega)).1 (hSin (by omega)).2
  have n2 : (n:ℝ)+2 ≠ 0 := by intro h; apply guard1; linarith only [h]
  have ni2 : n ≠ -2 := by exact_mod_cast guard1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (Real.sin (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 1 dom0)
  have power0_2 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "b" * (Real.sin (env "e" + (env "f" * t))))^n = W0
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13788
  description := "RUBI 4.1.10 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:21" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#21"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals[0]!).2 (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx2 : intValue? ((((n:ℝ) + 2) + -1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx11 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx12 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx16 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx17 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  have guard0 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard0
  have bound0 : n < -1 := by exact_mod_cast guard0
  have guard1 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard1
  have guard2 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard2
  have bound2 : 1 < m := by exact_mod_cast guard2
  have guard3 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at h0
  repeat' casesm* _ ∧ _
  have hSin : n < 0 → env "b" ≠ 0 ∧ Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hProd := mul_ne_zero (hSin (by omega)).1 (hSin (by omega)).2
  have n2 : (n:ℝ)+2 ≠ 0 := by intro h; apply guard1; linarith only [h]
  have ni2 : n ≠ -2 := by exact_mod_cast guard1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (Real.sin (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 1 dom1)
  have power1_2 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "b" * (Real.sin (env "e" + (env "f" * t))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section04_01_10.real_zpow_add_one_and_add_two (z : ℝ) (k : ℤ) (h : k < 0 → z ≠ 0) :
    z^(k+1)=z^k*z ∧ z^(k+2)=z^k*z^2 := by
  have h₁ := real_zpow_add_one_of_neg_imp_ne_zero h
  have h₂ := real_zpow_add_one_of_neg_imp_ne_zero (x:=z) (m:=k+1) (fun hi => h (by omega))
  refine ⟨h₁, ?_⟩
  rw [show k+2=k+1+1 by omega, h₂, h₁]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 12647
  description := "RUBI 4.1.10 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "trigGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1300000 in
theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.conditions rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.body rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result))
    ((rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hx
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hx
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc2
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en] at h0
  repeat' casesm* _ ∧ _
  have hnpos : 1 < kn := by exact_mod_cast hc0
  have hmB : 1 < km := by exact_mod_cast hc1
  clear hcs hF
  have hnne : (kn:ℝ)≠0 := by linarith only [hc0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en]
  case refine_9 =>
    obtain ⟨sw1, sw2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "b" * Real.sin (env "e"+env "f"*t)) (kn-2) (by omega)
    have w1 : (env "b" * Real.sin (env "e"+env "f"*t))^(kn-1)=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t)) := by convert sw1 using 2; omega
    have w2 : (env "b" * Real.sin (env "e"+env "f"*t))^kn=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t))^2 := by convert sw2 using 2; omega
    obtain ⟨sl1, sl2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "c" + env "d"*t) (km-2) (by omega)
    have l1 : (env "c" + env "d"*t)^(km-1)=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t) := by convert sl1 using 2; omega
    have l2 : (env "c" + env "d"*t)^km=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t)^2 := by convert sl2 using 2; omega
    simp only [w1,w2,l1,l2, show kn + -2=kn-2 by omega, show km + -2=km-2 by omega]
    generalize (env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)=P
    generalize (env "c" + env "d"*t)^(km-2)=Q
    have circ := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
    generalize Real.sin (env "e"+env "f"*t)=S at circ ⊢
    generalize Real.cos (env "e"+env "f"*t)=T at circ ⊢
    have hT : T^2=1-S^2 := by linarith only [circ]
    field_simp [*]
    ring_nf
    rw [hT]
    ring
  all_goals (repeat' apply And.intro) <;> trigGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule019LinearPowerTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "n")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 2)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.int (-2)) (.var "m"),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12741
  description := "RUBI 4.1.10 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:19" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#19"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "trigGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1300000 in
theorem rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.conditions rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.result rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.result))
    ((rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.integrals[0]!).2) ((rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hx
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hx
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc2
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en] at h0
  repeat' casesm* _ ∧ _
  have hnpos : 1 < kn := by exact_mod_cast hc0
  have hmB : km < -2 := by exact_mod_cast hc1
  clear hcs hF
  have hL : (env "c" + env "d"*t) ≠ 0 := by
    apply (show km<0 → (env "c" + env "d"*t) ≠ 0 by assumption)
    omega
  have hden : (km:ℝ)+2 ≠ 0 := by linarith only [hc1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en]
  case refine_9 =>
    obtain ⟨sw1, sw2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "b" * Real.sin (env "e"+env "f"*t)) (kn-2) (by omega)
    have w1 : (env "b" * Real.sin (env "e"+env "f"*t))^(kn-1)=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t)) := by convert sw1 using 2; omega
    have w2 : (env "b" * Real.sin (env "e"+env "f"*t))^kn=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t))^2 := by convert sw2 using 2; omega
    obtain ⟨l1, l2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "c" + env "d"*t) km (fun _ => hL)
    simp only [w1,w2,l1,l2, show kn + -2=kn-2 by omega]
    generalize (env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)=P
    generalize (env "c" + env "d"*t)^km=Q
    have circ := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
    generalize Real.sin (env "e"+env "f"*t)=S at circ ⊢
    generalize Real.cos (env "e"+env "f"*t)=T at circ ⊢
    have hT : T^2=1-S^2 := by linarith only [circ]
    field_simp [*]
    ring_nf
    rw [hT]
    ring
  all_goals (repeat' apply And.intro) <;> trigGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule001LinearPowerTimesSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12646
  description := "RUBI 4.1.10 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:1" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#1"

/-- integration.rubi04_01_10Rule015LinearTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 12879
  description := "RUBI 4.1.10 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:15" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#15"

/-- integration.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12740
  description := "RUBI 4.1.10 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#2"

/-- integration.rubi04_01_10Rule008SinOverLinearExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule008SinOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule008SinOverLinearExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13021
  description := "RUBI 4.1.10 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#8"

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

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : _) := (intValue?_eq_some_iff _ _).1 hkm
  have hgt : (0 : ℝ) < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hjpos : 0 < j := by
    rw [hm] at hgt; exact_mod_cast hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards with w
    simp [Defined, eval, FieldInterpretation.real, em1, hj1]
  · filter_upwards with w
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkm, hj0, hf]
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (j - 1) *
        Real.cos (env "e" + env "f" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result) =
        fun w => -(env "c" + env "d" * w) ^ j * Real.cos (env "e" + env "f" * w) * (env "f")⁻¹ +
          env "d" * env "m" * (env "f")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkm]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body =
        (env "c" + env "d" * t) ^ j * Real.sin (env "e" + env "f" * t) := by
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hL2 : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t hL
    have hC := (Real.hasDerivAt_cos _).comp t hL2
    refine ((((hP.neg).mul hC).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show ((j : ℤ) : _) = env "m" from hm.symm]
    field_simp
    ring

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hm : env "m" = (j : _) := (intValue?_eq_some_iff _ _).1 hkm
  have hgt : (0 : ℝ) < (env "m").re := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hjpos : 0 < j := by
    rw [hm] at hgt; simpa using hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards with w
    simp [Defined, eval, FieldInterpretation.complex, em1, hj1]
  · filter_upwards with w
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkm, hj0, hf]
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (j - 1) *
        Complex.cos (env "e" + env "f" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result) =
        fun w => -(env "c" + env "d" * w) ^ j * Complex.cos (env "e" + env "f" * w) * (env "f")⁻¹ +
          env "d" * env "m" * (env "f")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkm]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body =
        (env "c" + env "d" * t) ^ j * Complex.sin (env "e" + env "f" * t) := by
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hL2 : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t hL
    have hC := (Complex.hasDerivAt_cos _).comp t hL2
    refine ((((hP.neg).mul hC).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show ((j : ℤ) : _) = env "m" from hm.symm]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.conditions rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body → env "c" +
      env "d" * w ≠ 0 := by
    intro w h
    simpa [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd] using hD w hw
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (Real.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result) =
        fun w => Real.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I1" w +
            Real.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring_nf
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body =
        Real.sin (env "e" + env "f" * t) * (env "c" + env "d" * t)⁻¹ := by
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [show Real.sin (env "e" + env "f" * t) =
        Real.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
        Real.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) +
        Real.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
            Real.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) by
      rw [← Real.sin_add]; congr 1; field_simp; ring]
    ring

theorem rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.conditions rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simpa [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd] using hD w hw
    · filter_upwards [hF] with w hw
      simpa [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Complex.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (Complex.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) *
        (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.result) =
        fun w => Complex.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I1" w +
            Complex.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring_nf
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule008SinOverLinearExpansionNondegenerate.body =
        Complex.sin (env "e" + env "f" * t) * (env "c" + env "d" * t)⁻¹ := by
      simp [rubi04_01_10Rule008SinOverLinearExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [show Complex.sin (env "e" + env "f" * t) =
        Complex.sin ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
        Complex.cos (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) +
        Complex.cos ((env "d" * env "e" - env "c" * env "f") * (env "d")⁻¹) *
            Complex.sin (env "c" * env "f" * (env "d")⁻¹ + env "f" * t) by
      rw [← Complex.sin_add]; congr 1; field_simp; ring]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "c" + (env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" + (env "d" * t))) ^ (m + 1) *
        Real.cos ((env "e" + (env "f" * t)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result) =
            fun w => ((((env "c" + (env "d" * w))) ^ (m + 1) *
            Real.sin ((env "e" + (env "f" * w)))) * ((env "d" * (env "m" + 1)))⁻¹) +
            (((-1) * env "f") * ((env "d" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body =
        ((env "c" + (env "d" * t))) ^ (m) * Real.sin ((env "e" + (env "f" * t))) := by
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) → (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (hasDerivAt_const t (((env "d" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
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
      linear_combination
    · have hdm : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * t))) ^ m = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * t))) ^ (m + 1) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * t))) ^ (m + 2) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * t))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "c" + (env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" + (env "d" * t))) ^ (m + 1) *
        Complex.cos ((env "e" + (env "f" * t)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result) =
            fun w => ((((env "c" + (env "d" * w))) ^ (m + 1) *
            Complex.sin ((env "e" + (env "f" * w)))) * ((env "d" * (env "m" + 1)))⁻¹) +
            (((-1) * env "f") * ((env "d" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body =
        ((env "c" + (env "d" * t))) ^ (m) * Complex.sin ((env "e" + (env "f" * t))) := by
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) → (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (hasDerivAt_const t (((env "d" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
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
      linear_combination
    · have hdm : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * t))) ^ m = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * t))) ^ (m + 1) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * t))) ^ (m + 2) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * t))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc1
  have hn1_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc1
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body →
      (m < 0 → (env "b" * Real.sin ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1_0 hn1_1 ⊢
    try tauto
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + (env "d" * t)) *
        ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "b" * Real.sin ((env "e" + (env "f" * w))))) ^ (m)) *
            (((env "f") ^ 2 * (env "n") ^ 2))⁻¹) +
            ((((((-1) * env "b") * (env "c" + (env "d" * w))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "b" * Real.sin ((env "e" + (env "f" * w))))) ^ (m - 1)) *
            ((env "f" * env "n"))⁻¹)) + (((env "b") ^ 2 * (env "n" + (-1))) * (env "n")⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body =
        (env "c" + (env "d" * t)) * ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) := by
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f") ^ 2 * (env "n") ^ 2))⁻¹))).add (((((hasDerivAt_const t (((-1) * env "b"))).mul ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((env "f" * env "n"))⁻¹)))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℝ)^2 +
          env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℝ) -
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℝ)^2 +
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℝ)) * hP

set_option maxHeartbeats 1000000 in
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc1
  have hn1_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc1
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body →
      (m < 0 → (env "b" * Complex.sin ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1_0 hn1_1 ⊢
    try tauto
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + (env "d" * t)) *
        ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm2, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "b" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m)) *
            (((env "f") ^ 2 * (env "n") ^ 2))⁻¹) +
            ((((((-1) * env "b") * (env "c" + (env "d" * w))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "b" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m - 1)) *
            ((env "f" * env "n"))⁻¹)) + (((env "b") ^ 2 * (env "n" + (-1))) * (env "n")⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body =
        (env "c" + (env "d" * t)) * ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) :=
        by
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f") ^ 2 * (env "n") ^ 2))⁻¹))).add (((((hasDerivAt_const t (((-1) * env "b"))).mul ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((env "f" * env "n"))⁻¹)))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℂ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℂ)^2 +
          env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℂ) -
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℂ)^2 +
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℂ)) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #22: rewriting as the same integral. -/
theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #1: lowering `m` by 1. -/
theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions
      rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result
      rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.10 #2: raising `m` by 1. -/
theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions
      rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result
      rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.10 #15: lowering `n` by 2. -/
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add
    ((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.10 #16: splitting into two integrals. -/
theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.conditions
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.body rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_complex : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.10 #19: splitting into two integrals. -/
theorem rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord2.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (c + d * t) (m + 2) = P.pow (c + d * t) m * (c + d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) (m + 2) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

/-- 4.1.10 #20: raising `n` by 2. -/
theorem rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((K.hasDerivAt_comp_div
    (f := fun v => b * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + 1) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + 2) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + 2) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.10 #21: splitting into two integrals. -/
theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hl2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + 1) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + 2) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + 2) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.10 #14: splitting into two integrals. -/
theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.conditions
      rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.body rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.result
      rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.integrals := by
  intro env _ t hF
  simp [rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 h1 h2
  have hx1 := fc.double (2 * e + f * t) (e + f * t * 2⁻¹) (by field_simp)
  have hsc0 := fc.sq (e + f * t * 2⁻¹)
  generalize I.sin (e + f * t * 2⁻¹) = sn1 at *
  generalize I.cos (e + f * t * 2⁻¹) = cs1 at *
  have hsc2 := fc.sq (2 * e + f * t)
  generalize I.sin (2 * e + f * t) = sn2 at *
  generalize I.cos (2 * e + f * t) = cs2 at *
  generalize P.pow (c + d * t) m = W1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_real : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.HoldsForAllExponents .real :=
  rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_complex : rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion.HoldsForAllExponents .complex :=
  rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_complex_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_complex : rubi04_01_10Rule001LinearPowerTimesSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_real : rubi04_01_10Rule001LinearPowerTimesSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_real_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_complex_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_complex : rubi04_01_10Rule015LinearTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_real : rubi04_01_10Rule015LinearTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_complex : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_real : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_real_integer_exponents : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule019LinearPowerTimesSinPowerReduction_holds_complex : rubi04_01_10Rule019LinearPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction, rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "m")) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule019LinearPowerTimesSinPowerReduction_holds_real : rubi04_01_10Rule019LinearPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction, rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "m")) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule019LinearPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule019LinearPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction, rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "m")) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule019LinearPowerTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule019LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_complex : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_real : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_real_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule020LinearTimesSinPowerReduction_holds_complex : rubi04_01_10Rule020LinearTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction, rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule020LinearTimesSinPowerReduction_holds_real : rubi04_01_10Rule020LinearTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction, rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule020LinearTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule020LinearTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction, rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule020LinearTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule020LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_complex : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_real : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule008SinOverLinearExpansion_holds_complex_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule008SinOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule008SinOverLinearExpansion, rubi04_01_10Rule008SinOverLinearExpansionNondegenerate]) (by simp)
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule008SinOverLinearExpansion_holds_real_integer_exponents : rubi04_01_10Rule008SinOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule008SinOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule008SinOverLinearExpansion, rubi04_01_10Rule008SinOverLinearExpansionNondegenerate]) (by simp)
    rubi04_01_10Rule008SinOverLinearExpansionNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hplus : ∀ u : 𝕜, 2 * I.sin (u * 2⁻¹ + I.pi * 4⁻¹) ^ 2 = 1 + I.sin u)
    (hminus : ∀ u : 𝕜, 2 * I.sin (u * 2⁻¹ - I.pi * 4⁻¹) ^ 2 = 1 - I.sin u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.result
      rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n at *
  rcases hc with ⟨hab, ⟨k, rfl⟩, _, _, _, _, ha, hb, _, _⟩
  have heq : a + b * I.sin (e + f * x) =
      (2 * a) * I.sin (2⁻¹ * (e + I.pi * a * (2 * b)⁻¹) + f * x * 2⁻¹) ^ 2 := by
    have h : (a - b) * (a + b) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp h with h | h
    · have h := sub_eq_zero.mp h
      subst b
      rw [show 2⁻¹ * (e + I.pi * a * (2 * a)⁻¹) + f * x * 2⁻¹ =
          (e + f * x) * 2⁻¹ + I.pi * 4⁻¹ by field_simp; ring]
      linear_combination -a * hplus (e + f * x)
    · have h : b = -a := by linear_combination h
      subst b
      rw [show 2⁻¹ * (e + I.pi * a * (2 * -a)⁻¹) + f * x * 2⁻¹ =
          (e + f * x) * 2⁻¹ - I.pi * 4⁻¹ by field_simp; ring]
      linear_combination -a * hminus (e + f * x)
  rw [heq] at hF ⊢
  generalize I.sin (2⁻¹ * (e + I.pi * a * (2 * b)⁻¹) + f * x * 2⁻¹) = S at *
  have hS : S ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2 (by simp [h])
  refine ⟨⟨hF.1, hb, (L.powDefined_two_mul_int_iff_ne_zero k).2 hS⟩,
    L.pow.int_defined _ _ (mul_ne_zero (by norm_num) ha), ?_⟩
  have hk : (2 : 𝕜) * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hk, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
  ring

private theorem half_angle_square_real (u : ℝ) : 2 * Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 = 1 + Real.sin u := by
  have h := halfAnglePlusQuarterPiLaws_real (E := HeadInterpretation.none) |>.sin u
  have hc := Real.sin_sq_add_cos_sq (u * 2⁻¹ + Real.pi * 4⁻¹)
  change Real.sin u = Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 -
    Real.cos (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 at h
  linear_combination hc - h

private theorem half_angle_square_complex (u : ℂ) : 2 * Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 = 1 + Complex.sin u := by
  have h := halfAnglePlusQuarterPiLaws_complex (E := HeadInterpretation.none) |>.sin u
  have hc := Complex.sin_sq_add_cos_sq (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹)
  change Complex.sin u = Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 -
    Complex.cos (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 at h
  linear_combination hc - h

theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real half_angle_square_real (fun u => by
    have h := half_angle_square_real (-u)
    rw [Real.sin_neg, show -u * 2⁻¹ + Real.pi * 4⁻¹ = -(u * 2⁻¹ - Real.pi * 4⁻¹) by ring,
      Real.sin_neg, neg_sq] at h
    exact h)

theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex half_angle_square_complex (fun u => by
    have h := half_angle_square_complex (-u)
    rw [Complex.sin_neg, show -u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹ = -(u * 2⁻¹ - (Real.pi : ℂ) * 4⁻¹) by ring,
      Complex.sin_neg, neg_sq] at h
    exact h)

end OSR.Rubi
