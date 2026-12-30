module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules027To028
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_08.RefutationsOfLogPolylogProductAtCut -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

`Li_n(v)` for a function `v` of `x`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #25, in any interpretation with these laws. -/
theorem rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hD : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.conditions rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.body rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "q" = q, env "n" = n at *
  obtain ⟨⟨⟨-, hd1, hv⟩, -, h1⟩, -, hL⟩ := hF
  have H := pl.comp (s := n) (w := fun x => I.ext.fn "v" [x])
    (ρ := deriv (fun v => I.ext.fn "v" [v]) t * (I.ext.fn "v" [t])⁻¹) hL.self_of_nhds
    (h1.self_of_nhds.elim id (K.ne_zero _ _))
    (hv.self_of_nhds.hasDerivAt.congr_deriv (by
      have := h1.self_of_nhds.elim id (K.ne_zero _ _)
      field_simp))
  exact ⟨⟨hd1, hL⟩, (H.const_mul q).congr_deriv (by ring)⟩

/-- RUBI 8.8 #25, over ℝ. -/
theorem rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads])))
      (derivativeHeadHasItsMeaning_real (by simp [rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads]) hE)⟩

/-- RUBI 8.8 #25, over ℂ. -/
theorem rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi08_08Rule027DerivativeTimesPolylogOfFunctionOverFunctionClosedForm.heads]) hE)⟩

/-- RUBI 8.8 #26, in any interpretation with these laws. -/
theorem rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hD : DerivativeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.conditions rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.body rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.result rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, hd _, hD.val, hD.dom, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "q" = q, env "n" = n at *
  obtain ⟨-, -, hdu⟩ := hcs
  obtain ⟨⟨⟨⟨-, hd1, hv⟩, -, h1⟩, hu, hlu⟩, -, hL⟩ := hF
  have H := pl.comp (s := n) (w := fun x => I.ext.fn "v" [x])
    (ρ := deriv (fun v => I.ext.fn "v" [v]) t * (I.ext.fn "v" [t])⁻¹) hL.self_of_nhds
    (h1.self_of_nhds.elim id (K.ne_zero _ _))
    (hv.self_of_nhds.hasDerivAt.congr_deriv (by
      have := h1.self_of_nhds.elim id (K.ne_zero _ _)
      field_simp))
  have hu' : ∀ᶠ x in 𝓝 t, DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) x :=
    hu.eventually_nhds.mono fun x h => hdu x h
  have hu0 : ∀ᶠ x in 𝓝 t, ¬I.ext.fn "w" [x] = 0 ∨ P.powDefined (I.ext.fn "w" [x]) (-1) :=
    hlu.mono fun x h => .inl (hln _ h).1
  have hu1 : ∃ x, I.ext.fnDefined "w" [x] := ⟨t, hu.self_of_nhds⟩
  have HU := (hln _ hlu.self_of_nhds).2.2.comp t hu'.self_of_nhds.hasDerivAt
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((HU.const_mul q).fun_mul H |>.fun_add H1.fun_neg).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- RUBI 8.8 #26, over ℝ. -/
theorem rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads, Heads.polyLog, Heads.derivative, Heads.differentiable],
    fun E hE => rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads])))
      (derivativeHeadHasItsMeaning_real (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

end

end OSR.Rubi
