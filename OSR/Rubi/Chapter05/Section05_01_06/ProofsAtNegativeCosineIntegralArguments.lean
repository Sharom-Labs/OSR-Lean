module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! The real cosine or hyperbolic cosine integral in the printed result needs
 a positive argument. A negative argument can persist on a regular source neighborhood. -/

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

private theorem cosIntegral_defined (E : HeadInterpretation ℝ) {hs : List HeadSemantics}
    (hE : E.Admits HeadSemantics.real hs) (hm : Heads.cosIntegral ∈ hs) (u : ℝ) :
    E.headDefined ⟨"rubi1", "CosIntegral"⟩ [u] ↔ 0 < u :=
  (hE Heads.cosIntegral hm _ rfl [u]).2

/-- Restore the release selection tests without changing the written formula. -/
def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:15"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else -1
  have hd := cosIntegral_defined E hE (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm, env, hd] at bad
    linarith [Real.pi_pos, bad.1]
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (1 + -v ^ 2) := by nlinarith
    have hhi : (1 + -v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (1 + -v ^ 2)
    scale_defined [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:16"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else 1
  have hd := cosIntegral_defined E hE (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm, env, hd] at bad
    linarith [Real.pi_pos, bad.1]
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (-1 + v ^ 2) := by nlinarith
    have hhi : (-1 + v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (-1 + v ^ 2)
    scale_defined [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:24"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else -1
  have hd := cosIntegral_defined E hE (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, env, hd] at bad
    linarith [Real.pi_pos, bad.1.2]
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (1 + -v ^ 2) := by nlinarith
    have hhi : (1 + -v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (1 + -v ^ 2)
    scale_defined [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.ne']

/-- Restore the release selection tests without changing the written formula. -/
def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:25"
    conditions := [] }

/-- Head meanings are unchanged from the written rule. -/
noncomputable def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

/-- The cosine integral in the written result has no real value at the witness. -/
theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun s => if s = "a" then Real.pi + 1 else if s = "b" then -1 else 1
  have hd := cosIntegral_defined E hE (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])
  have bad := ((h.2 E hE).2 env (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, ConditionHoldsWithPowers]) 1 ?_).1.self_of_nhds
  · scale_defined [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, env, hd] at bad
    linarith [Real.pi_pos, bad.1.2]
  · filter_upwards [sample_near_one] with v ⟨hv, h2⟩
    have hlo : -1 ≤ (-1 + v ^ 2) := by nlinarith
    have hhi : (-1 + v ^ 2) ≤ 1 := by nlinarith
    have ha := positive_shift (-1 + v ^ 2)
    scale_defined [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, env, hv.ne', hlo, hhi, ha, ha.ne']

end OSR.Rubi
