module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules009To022
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-!
# The real formulas at a negative scale

A negative coefficient in the outer affine expression does not prevent its value
from being positive locally. It does, however, make a constant square root in
the primitive undefined.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem real_arccos_domain (u : ℝ) : FieldInterpretation.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

private theorem sample_near_one : ∀ᶠ v : ℝ in 𝓝 1, 0 < v ∧ v ^ 2 < 2 :=
  (lt_mem_nhds (by norm_num)).and ((continuousAt_pow (1 : ℝ) 2).eventually (gt_mem_nhds (by norm_num)))

private theorem positive_shift (u : ℝ) : 0 < (Real.pi + 1) + -Real.arccos u := by
  linarith [Real.arccos_le_pi u]

local macro "scale_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, Function.update, undefinedAtZerosOf, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, intValue_real_two, intValue_real_neg_one,
    Real.rpow_neg_one, Real.rpow_two, real_arccos_domain] $[$l]?)

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else -1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (1 + -v ^ 2) := by nlinarith
    have hhi : (1 + -v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (1 + -v ^ 2)
    scale_defined [r, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else 1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (-1 + v ^ 2) := by nlinarith
    have hhi : (-1 + v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (-1 + v ^ 2)
    scale_defined [r, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else -1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (1 + -v ^ 2) := by nlinarith
    have hhi : (1 + -v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (1 + -v ^ 2)
    scale_defined [r, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else 1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (-1 + v ^ 2) := by nlinarith
    have hhi : (-1 + v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (-1 + v ^ 2)
    scale_defined [r, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else -1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (1 + -v ^ 2) := by nlinarith
    have hhi : (1 + -v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (1 + -v ^ 2)
    scale_defined [r, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else 1
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne', Real.pi_pos.not_ge] at bad
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (-1 + v ^ 2) := by nlinarith
    have hhi : (-1 + v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (-1 + v ^ 2)
    scale_defined [r, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

end OSR.Rubi
