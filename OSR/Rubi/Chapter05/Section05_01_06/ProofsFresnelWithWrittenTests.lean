module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules009To022
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! The written Fresnel scales are singular at zero coefficient of the inverse angle. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def zeroAngleScaleEnv {𝕜 : Type} [Field 𝕜] (v : String) : 𝕜 :=
  if v = "b" then 0 else if v = "d" then -1 else 1

private theorem square_near_one_real : ∀ᶠ v : ℝ in 𝓝 1,
    v ≠ 0 ∧ -1 ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ 1 := by
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
    (continuousAt_pow (1 : ℝ) 2).eventually (gt_mem_nhds (show (1 : ℝ) ^ 2 < 2 by norm_num))]
      with v hv h2
  exact ⟨hv.ne', by linarith, by nlinarith [sq_nonneg v]⟩

private theorem square_near_one_complex : ∀ᶠ v : ℂ in 𝓝 1,
    v ≠ 0 ∧ 1 - (1 - v ^ 2) ^ 2 ∈ Complex.slitPlane := by
  have h : Continuous (fun v : ℂ => 1 - (1 - v ^ 2) ^ 2) := by fun_prop
  exact ((continuousAt_id : ContinuousAt (fun v : ℂ => v) 1).eventually_ne (show (1 : ℂ) ≠ 0 from one_ne_zero)).and
    (h.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

local macro "sample_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, zeroAngleScaleEnv, Function.update, undefinedAtZerosOf,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    intValue?_eq_some_iff, intValue_real_two, intValue_real_neg_one, Real.rpow_neg_one,
    Real.rpow_two] $[$l]?)

local macro "sample_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, zeroAngleScaleEnv, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, undefinedAtZerosOf, undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one] $[$l]?)

/-- Restore the printed selector, without specifying any sign of the Fresnel scale. -/
def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted : CalculusRule := { rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:9"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1)] }

noncomputable def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the Fresnel argument divides by `π b`. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2 zeroAngleScaleEnv ?_ (1 : ℝ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_real [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_real] with v ⟨hv, ha⟩
    sample_real [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact ⟨by linarith [ha.1], sq_nonneg v⟩
  · sample_real [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the Fresnel argument divides by `π b`. -/
theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2.2 zeroAngleScaleEnv ?_ (1 : ℂ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_complex [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_complex] with v ⟨hv, ha⟩
    sample_complex [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact (by simpa only [sub_eq_add_neg] using ha)
  · sample_complex [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

/-- Restore the printed selector, without specifying any sign of the Fresnel scale. -/
def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted : CalculusRule := { rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:17"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1)] }

noncomputable def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the Fresnel argument divides by `√(b c)`. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2 zeroAngleScaleEnv ?_ (1 : ℝ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_real [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_real] with v ⟨hv, ha⟩
    sample_real [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact ⟨by linarith [ha.1], sq_nonneg v⟩
  · sample_real [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the Fresnel argument divides by `√(b c)`. -/
theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2.2 zeroAngleScaleEnv ?_ (1 : ℂ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_complex [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_complex] with v ⟨hv, ha⟩
    sample_complex [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact ⟨by simpa only [sub_eq_add_neg] using ha, Or.inl (by simp [ComplexFunctions.sqrt])⟩
  · sample_complex [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

/-- Restore the printed selector, without specifying any sign of the Fresnel scale. -/
def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted : CalculusRule := { rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:20"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1)] }

noncomputable def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the first term of the result divides by `b d x √(a + b θ)`. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2 zeroAngleScaleEnv ?_ (1 : ℝ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_real [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_real] with v ⟨hv, ha⟩
    sample_real [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact ⟨by linarith [ha.1], sq_nonneg v⟩
  · sample_real [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

/-- At `a = c = x = 1`, `b = 0`, and `d = -1`, the source is regular but the first term of the result divides by `b d x √(a + b θ)`. -/
theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2.2 zeroAngleScaleEnv ?_ (1 : ℂ) ?_).1.self_of_nhds)
  rotate_left
  · intro c hc
    have hs : c = .eq (.pow (.var "c") (.int 2)) (.int 1) := by simpa only [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, List.mem_singleton] using hc
    subst c
    sample_complex [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate]
  · filter_upwards [square_near_one_complex] with v ⟨hv, ha⟩
    sample_complex [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, hv, ha, sub_eq_add_neg]
    exact (by simpa only [sub_eq_add_neg] using ha)
  · sample_complex [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedArgumentsWithPowers, evalArgumentsWithPowers] at bad

noncomputable def negativeAngleScaleEnv (v : String) : ℝ :=
  if v = "b" ∨ v = "d" then -1 else if v = "a" then Real.pi + 1 else 1

private theorem positive_negative_angle_shift (v : ℝ) :
    0 < (Real.pi + 1) - Real.arcsin (1 - v ^ 2) := by
  linarith [Real.arcsin_le_pi_div_two (1 - v ^ 2), Real.pi_pos]

theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_negative_scale_witness (E : HeadInterpretation ℝ) :
    (∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" v) rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.body) ∧
    ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" 1) rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.result := by
  constructor
  · filter_upwards [square_near_one_real] with v ⟨_, ha⟩
    have hp : 0 < (Real.pi + 1) + -Real.arcsin (1 + -v ^ 2) := by
      simpa only [sub_eq_add_neg] using positive_negative_angle_shift v
    sample_real [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      hp, Real.sqrt_ne_zero'.mpr hp, Real.rpow_pos_of_pos hp, sub_eq_add_neg]
    exact ⟨⟨by linarith [ha.1], sq_nonneg v⟩, by linarith⟩
  · sample_real [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, Real.pi_pos, Real.pi_pos.ne']

theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_negative_scale_witness (E : HeadInterpretation ℝ) :
    (∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" v) rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.body) ∧
    ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" 1) rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.result := by
  constructor
  · filter_upwards [square_near_one_real] with v ⟨_, ha⟩
    have hp : 0 < (Real.pi + 1) + -Real.arcsin (1 + -v ^ 2) := by
      simpa only [sub_eq_add_neg] using positive_negative_angle_shift v
    sample_real [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      hp, Real.sqrt_ne_zero'.mpr hp, Real.rpow_pos_of_pos hp, sub_eq_add_neg]
    exact ⟨⟨by linarith [ha.1], sq_nonneg v⟩, by linarith⟩
  · sample_real [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, Real.pi_pos, Real.pi_pos.ne']

theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_negative_scale_witness (E : HeadInterpretation ℝ) :
    (∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" v) rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.body) ∧
    ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeAngleScaleEnv "x" 1) rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.result := by
  constructor
  · filter_upwards [square_near_one_real] with v ⟨_, ha⟩
    have hp : 0 < (Real.pi + 1) + -Real.arcsin (1 + -v ^ 2) := by
      simpa only [sub_eq_add_neg] using positive_negative_angle_shift v
    sample_real [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      hp, Real.sqrt_ne_zero'.mpr hp, Real.rpow_pos_of_pos hp, sub_eq_add_neg]
    exact ⟨by linarith [ha.1], sq_nonneg v⟩
  · sample_real [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, negativeAngleScaleEnv,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, Real.pi_pos, Real.pi_pos.ne']

/-- With either scale zero, the angle-dependent value of the integrand is constant
in x on its existing source domain. Read the same source in the primitive. -/
def constantAngleVariant (r : CalculusRule) (id : String) : CalculusRule :=
  { r with
    id := id
    excluded := []
    conditions := r.conditions ++ [.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))]
    result := .app2 .mul (.var r.x) r.body }

private theorem holds_constant_body_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {r : CalculusRule} (hr : r.shape = .antideriv)
    (hG : ∀ env t, D (Function.update env r.x t) r.body →
      D (Function.update env r.x t) r.result)
    (he : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v t,
      evalWithPowers I P (Function.update env r.x v) r.body =
        evalWithPowers I P (Function.update env r.x t) r.body)
    (hR : ∀ env v, evalWithPowers I P (Function.update env r.x v) r.result =
      v * evalWithPowers I P (Function.update env r.x v) r.body) :
    r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hr]
  intro env hc t hD
  refine ⟨hD.mono (hG env), ?_⟩
  have h : HasDerivAt (fun v : 𝕜 => v * evalWithPowers I P (Function.update env r.x t) r.body)
      (evalWithPowers I P (Function.update env r.x t) r.body) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const
      (evalWithPowers I P (Function.update env r.x t) r.body)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact (hR env v).trans (congrArg (v * ·) (he env hc v t))

def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle : CalculusRule :=
  constantAngleVariant rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle"


theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_real :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .real := by
  change rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_complex :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .complex := by
  change rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle : CalculusRule :=
  constantAngleVariant rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle"


theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_real :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .real := by
  change rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_complex :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .complex := by
  change rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle : CalculusRule :=
  constantAngleVariant rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle"


theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_real :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .real := by
  change rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle_holds_complex :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsForAllExponents .complex := by
  change rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    simpa [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted])
    have hz : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex] using z
    rcases hz with hb | hd <;> simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormConstantAngle, constantAngleVariant, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, *]
  · intro env t
    rfl

end OSR.Rubi
