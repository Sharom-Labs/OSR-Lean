module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Registry
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules019To136
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^p Li_s(u)`, where `f` is `arctanh (c x)` or `arctanh (1 / (c x))` and `u` or `1 - u` is
`±(1 - 2 / (1 ± c x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 7.3.1 #137, in any interpretation with these laws. -/
theorem rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (c * v)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (hasDerivAt_arctanh_const_mul ic hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #137, over ℝ. -/
theorem rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #137, over ℂ off the branch cut of `ln(u)`. The conditions make `u` vary: it satisfies
`(1 - u)² = (1 - 2/(1 + c x))²`. -/
theorem rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or] at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      subst he
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hq.mono fun v hv h => by
        refine hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - env "c" * v) * h
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := env "c") hc
          (hu.eventually_nhds.mono fun v h => hdu v h) h1 ?_).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      filter_upwards [hu, h1] with v h h1
      have h3 := hag v h (by simpa using h1)
      linear_combination h3)
    fun E hE => rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule129PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut one_sub_mem_polyLogPlane

/-- RUBI 7.3.1 #138, in any interpretation with these laws. -/
theorem rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using hasDerivAt_arctanh_inv_const_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #138, over ℝ. -/
theorem rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #138, over ℂ off the branch cut of `ln(u)`. The conditions make `u` vary: it satisfies
`(1 - u)² = (1 - 2/(1 + c x))²`. -/
theorem rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or] at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      subst he
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hq.mono fun v hv h => by
        refine hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - env "c" * v) * h
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := env "c") hc
          (hu.eventually_nhds.mono fun v h => hdu v h) h1 ?_).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      filter_upwards [hu, h1] with v h h1
      have h3 := hag v h (by simpa using h1)
      linear_combination h3)
    fun E hE => rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule130PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut one_sub_mem_polyLogPlane

/-- RUBI 7.3.1 #139, in any interpretation with these laws. -/
theorem rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (c * v)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (hasDerivAt_arctanh_const_mul ic hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #139, over ℝ. -/
theorem rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #139, over ℂ off the branch cut of `ln(u)`. The conditions make `u` vary: it satisfies
`(1 - u)² = (1 - 2/(1 - c x))²`. -/
theorem rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or] at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      subst he
      have h1 : ∀ᶠ v in 𝓝 t, 1 + -env "c" * v ≠ 0 := hq.mono fun v hv h => by
        refine hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + env "c" * v) * h
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := -env "c") (neg_ne_zero.2 hc)
          (hu.eventually_nhds.mono fun v h => hdu v h) h1 ?_).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      filter_upwards [hu, h1] with v h h1
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul] at h3 ⊢
      linear_combination h3)
    fun E hE => rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule131PowerOfLinearInArctanhTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut one_sub_mem_polyLogPlane

/-- RUBI 7.3.1 #140, in any interpretation with these laws. -/
theorem rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using hasDerivAt_arctanh_inv_const_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #140, over ℝ. -/
theorem rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #140, over ℂ off the branch cut of `ln(u)`. The conditions make `u` vary: it satisfies
`(1 - u)² = (1 - 2/(1 - c x))²`. -/
theorem rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      have hd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, -not_or] at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      subst he
      have h1 : ∀ᶠ v in 𝓝 t, 1 + -env "c" * v ≠ 0 := hq.mono fun v hv h => by
        refine hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + env "c" * v) * h
      refine ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_sq_eq (k := -env "c") (neg_ne_zero.2 hc)
          (hu.eventually_nhds.mono fun v h => hdu v h) h1 ?_).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      filter_upwards [hu, h1] with v h h1
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul] at h3 ⊢
      linear_combination h3)
    fun E hE => rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule132PowerOfLinearInArccothTimesLogOfFunctionOverQuadraticBinomialReduction.heads]) hE).complex_away_from_log_cut one_sub_mem_polyLogPlane

/-- RUBI 7.3.1 #141, in any interpretation with these laws. -/
theorem rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (c * v)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (hasDerivAt_arctanh_const_mul ic hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #141, over ℝ. -/
theorem rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #141, over ℂ. -/
theorem rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule133PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #142, in any interpretation with these laws. -/
theorem rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using hasDerivAt_arctanh_inv_const_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #142, over ℝ. -/
theorem rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #142, over ℂ. -/
theorem rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule134PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #143, in any interpretation with these laws. -/
theorem rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (c * v)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (hasDerivAt_arctanh_const_mul ic hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #143, over ℝ. -/
theorem rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #143, over ℂ. -/
theorem rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule135PowerOfLinearInArctanhTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #144, in any interpretation with these laws. -/
theorem rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (ha : AgreeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.conditions rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.body rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.result rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := eventually_pow_defined_of_int_shift (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.hasDerivAt_arctanh_pow_mul_polyLog (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using hasDerivAt_arctanh_inv_const_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #144, over ℝ. -/
theorem rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_real (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

/-- RUBI 7.3.1 #144, over ℂ. -/
theorem rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads])))
      (agreeHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_04Rule136PowerOfLinearInArccothTimesPolylogOfFunctionOverQuadraticBinomialReduction.heads]) hE)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.body rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.result rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ h2
  rw [neg_one_mul (I.ext.fn "u" [x]), h7]
  exact ⟨⟨⟨⟨⟨h1, h5⟩, h3⟩, h4⟩, ⟨⟨h1, h6⟩, h3⟩, h4⟩, by ring⟩

theorem rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads, Heads.agree], fun E _ => rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads, Heads.agree],
      fun E _ => rubi07_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.body rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.result rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ h2
  rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring,
    one_mul (I.ext.fn "u" [x])⁻¹, h7]
  exact ⟨⟨⟨⟨⟨h1, h5⟩, h3⟩, h4⟩, ⟨⟨h1, h6⟩, h3⟩, h4⟩, by ring⟩

theorem rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads, Heads.agree], fun E _ => rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads, Heads.agree],
      fun E _ => rubi07_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.body rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.result rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ h2
  rw [neg_one_mul (I.ext.fn "u" [x]), h7]
  exact ⟨⟨⟨⟨⟨h1, h5⟩, h3⟩, h4⟩, ⟨⟨h1, h6⟩, h3⟩, h4⟩, by ring⟩

theorem rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads, Heads.agree], fun E _ => rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.heads, Heads.agree],
      fun E _ => rubi07_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.body rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.result rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ h2
  rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring,
    one_mul (I.ext.fn "u" [x])⁻¹, h7]
  exact ⟨⟨⟨⟨⟨h1, h5⟩, h3⟩, h4⟩, ⟨⟨h1, h6⟩, h3⟩, h4⟩, by ring⟩

theorem rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads, Heads.agree], fun E _ => rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.heads, Heads.agree],
      fun E _ => rubi07_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
