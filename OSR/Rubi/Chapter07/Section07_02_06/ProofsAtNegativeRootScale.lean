module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules005To013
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

private theorem real_arccosh_domain (u : ℝ) : FieldInterpretation.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

private theorem sample_near_one (c : ℝ) (hc : 1 < c + 3) :
    ∀ᶠ v : ℝ in 𝓝 1, v ≠ 0 ∧ 1 ≤ c + 3 * v ^ 2 ∧ 0 < (Real.arcosh (c + 3) + 1) + -Real.arcosh (c + 3 * v ^ 2) := by
  have hP : ContinuousAt (fun v : ℝ => c + 3 * v ^ 2) 1 := by fun_prop
  have hnear := hP.eventually (lt_mem_nhds (by simpa using hc))
  have hC : ContinuousAt Real.arcosh (c + 3 * (1 : ℝ) ^ 2) :=
    Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds (by simpa using hc))
  have hV : ContinuousAt (fun v : ℝ => Real.arcosh (c + 3 * v ^ 2)) 1 := ContinuousAt.comp (f := fun v : ℝ => c + 3 * v ^ 2) hC hP
  have hp := hV.eventually (gt_mem_nhds (show Real.arcosh (c + 3 * (1 : ℝ) ^ 2) < Real.arcosh (c + 3) + 1 by simp))
  filter_upwards [hnear, hp, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hp hpos
  exact ⟨hpos.ne', hv.le, by linarith⟩

local macro "scale_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, Function.update, undefinedAtZerosOf, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, intValue_real_two, intValue_real_neg_one,
    Real.rpow_neg_one, Real.rpow_two, real_arccosh_domain] $[$l]?)

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (1 : ℝ) + 3 = 4 by norm_num] at ha
    have hlt : Real.arcosh (1 + 3 * v ^ 2) < Real.arcosh 4 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (-1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := (h.2 E hE env (by scale_defined [r, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (-1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (-1 : ℝ) + 3 = 2 by norm_num] at ha
    have hlt : Real.arcosh (-1 + 3 * v ^ 2) < Real.arcosh 2 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (1 : ℝ) + 3 = 4 by norm_num] at ha
    have hlt : Real.arcosh (1 + 3 * v ^ 2) < Real.arcosh 4 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (-1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := (h.2 E hE env (by scale_defined [r, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (-1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (-1 : ℝ) + 3 = 2 by norm_num] at ha
    have hlt : Real.arcosh (-1 + 3 * v ^ 2) < Real.arcosh 2 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := ((h.2 E hE).2 env (by scale_defined [r, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (1 : ℝ) + 3 = 4 by norm_num] at ha
    have hlt : Real.arcosh (1 + 3 * v ^ 2) < Real.arcosh 4 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

/-- At a negative scale the real source is regular near one, but the written primitive is undefined. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm_not_holds_real :
    ¬ rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (-1 + 3) + 1 else if s = "b" then -1 else 3
  have bad := (h.2 E hE env (by scale_defined [r, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env]) 1 ?_).1.self_of_nhds
  · scale_defined [r, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env, Real.pi_pos, Real.pi_pos.ne'] at bad
  · filter_upwards [sample_near_one (-1) (by norm_num)] with v ⟨hv, hd, ha⟩
    rw [show (-1 : ℝ) + 3 = 2 by norm_num] at ha
    have hlt : Real.arcosh (-1 + 3 * v ^ 2) < Real.arcosh 2 + 1 := by linarith
    scale_defined [r, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.le, hlt, hlt.le, (Real.sqrt_pos.2 ha).ne', Real.rpow_pos_of_pos ha]

end OSR.Rubi
