module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules008To015
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! The real cosine or hyperbolic cosine integral in the printed result needs
 a positive argument. A negative argument can persist on a regular source neighborhood. -/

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

private theorem coshIntegral_defined (E : HeadInterpretation ℝ) {hs : List HeadSemantics}
    (hE : E.Admits HeadSemantics.real hs) (hm : Heads.coshIntegral ∈ hs) (u : ℝ) :
    E.headDefined ⟨"rubi1", "CoshIntegral"⟩ [u] ↔ 0 < u :=
  (hE Heads.coshIntegral hm _ rfl [u]).2

/-- Restore the release selection tests without changing the written formula. -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:8"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (1 + 3) + 1 else if s = "b" then -1 else 3
  have hd := coshIntegral_defined E hE (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, env, hd] at bad
  · filter_upwards [sample_near_one (1) (by norm_num)] with v ⟨hv, hd, ha⟩
    norm_num at ha
    scale_defined [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:9"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (-1 + 3) + 1 else if s = "b" then -1 else 3
  have hd := coshIntegral_defined E hE (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads])
  have bad := (h.2 E hE env (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, env, hd] at bad
  · filter_upwards [sample_near_one (-1) (by norm_num)] with v ⟨hv, hd, ha⟩
    norm_num at ha
    scale_defined [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:14"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (1 + 3) + 1 else if s = "b" then -1 else 3
  have hd := coshIntegral_defined E hE (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hd] at bad
  · filter_upwards [sample_near_one (1) (by norm_num)] with v ⟨hv, hd, ha⟩
    norm_num at ha
    scale_defined [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm with
    id := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:15"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.arcosh (-1 + 3) + 1 else if s = "b" then -1 else 3
  have hd := coshIntegral_defined E hE (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads])
  have bad := (h.2 E hE env (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hd] at bad
  · filter_upwards [sample_near_one (-1) (by norm_num)] with v ⟨hv, hd, ha⟩
    norm_num at ha
    scale_defined [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormAsPrinted, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm, env, hv, hd, ha, ha.ne']

end OSR.Rubi
