module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ArctanPolyLog
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^p Li_s(u)` over ℂ off the branch cuts, where `f` is `arctan(c x)` or `arctan(1/(c x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.4 #117 off the branch cuts. -/
theorem rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(complexAwayFromLogCut E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => (complexAwayFromLogCut E).arctan (c * v)) (w := fun v => 1 + -(complexAwayFromLogCut E).ext.fn "u" [v])
    (b := b) (s := 1) (γ := -1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(complexAwayFromLogCut E).ext.fn "u" [t]) =
    (complexAwayFromLogCut E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #117, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := -(Complex.I * env "c")) (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hc)) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + (env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 + env "d" * (env "c" * v - Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + -(Complex.I * env "c") * v = 1 + -(Complex.I * (env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #118 off the branch cuts. -/
theorem rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(complexAwayFromLogCut E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (w := fun v => 1 + -(complexAwayFromLogCut E).ext.fn "u" [v])
    (b := -b) (s := 1) (γ := -1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  simp only [neg_mul_neg] at H
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(complexAwayFromLogCut E).ext.fn "u" [t]) =
    (complexAwayFromLogCut E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #118, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := -(Complex.I * env "c")) (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hc)) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + (env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 + env "d" * (env "c" * v - Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + -(Complex.I * env "c") * v = 1 + -(Complex.I * (env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #119 off the branch cuts. -/
theorem rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(complexAwayFromLogCut E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => (complexAwayFromLogCut E).arctan (c * v)) (w := fun v => 1 + -(complexAwayFromLogCut E).ext.fn "u" [v])
    (b := b) (s := 1) (γ := 1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(complexAwayFromLogCut E).ext.fn "u" [t]) =
    (complexAwayFromLogCut E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #119, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := (Complex.I * env "c")) (mul_ne_zero Complex.I_ne_zero hc) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + -(env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 - env "d" * (env "c" * v + Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + (Complex.I * env "c") * v = 1 + -(Complex.I * -(env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #120 off the branch cuts. -/
theorem rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(complexAwayFromLogCut E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (w := fun v => 1 + -(complexAwayFromLogCut E).ext.fn "u" [v])
    (b := -b) (s := 1) (γ := 1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  simp only [neg_mul_neg] at H
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(complexAwayFromLogCut E).ext.fn "u" [t]) =
    (complexAwayFromLogCut E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #120, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := (Complex.I * env "c")) (mul_ne_zero Complex.I_ne_zero hc) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + -(env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 - env "d" * (env "c" * v + Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + (Complex.I * env "c") * v = 1 + -(Complex.I * -(env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #121 off the branch cuts. -/
theorem rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => (complexAwayFromLogCut E).arctan (c * v)) (w := fun v => (complexAwayFromLogCut E).ext.fn "u" [v])
    (b := b) (s := k) (γ := -1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  refine (((H.const_mul (-1)).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #121, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      
      subst he
      exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩)
    fun E hE => rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #122 off the branch cuts. -/
theorem rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (w := fun v => (complexAwayFromLogCut E).ext.fn "u" [v])
    (b := -b) (s := k) (γ := -1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  simp only [neg_mul_neg] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #122, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, -⟩, -⟩ := hF
      subst he
      exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩)
    fun E hE => rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #123 off the branch cuts. -/
theorem rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => (complexAwayFromLogCut E).arctan (c * v)) (w := fun v => (complexAwayFromLogCut E).ext.fn "u" [v])
    (b := b) (s := k) (γ := 1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  refine (((H.const_mul 1).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #123, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      
      subst he
      exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩)
    fun E hE => rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #124 off the branch cuts. -/
theorem rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.result
      rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]))
  have ha := (agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (complexAwayFromLogCut E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_linear_arctan_pow_mul_polyLog (f := fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (w := fun v => (complexAwayFromLogCut E).ext.fn "u" [v])
    (b := -b) (s := k) (γ := 1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  simp only [neg_mul_neg] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #124, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, -⟩, -⟩ := hF
      subst he
      exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩)
    fun E hE => rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex_away_from_log_cut hE

end

end OSR.Rubi
