module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules003To058
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

The logarithm integrand is the derivative of a dilogarithm (`PolyLogDerivativeLaws`, in
`OSR.Toolkit.PolyLog`).  Over ℂ the integrand is also defined where the argument of its logarithm is on the branch cut of
`ln`, and there `PolyLog` is not defined; so the proof is over ℝ only. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi03_03Rule003LogOfBinomialOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D)
    (A : PowerAlgebraLaws I P) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_03Rule003LogOfBinomialOverXClosedForm.conditions rubi03_03Rule003LogOfBinomialOverXClosedForm.body
      rubi03_03Rule003LogOfBinomialOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi03_03Rule003LogOfBinomialOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hcd, -, -, -, hn⟩ := hcs
  obtain ⟨⟨hp, hl⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hD : ∀ᶠ x in 𝓝 t, -(c * e * P.pow x n) ∈ D := hl.mono fun x hx => by
    have := hlD _ hx
    rwa [show 1 - c * (d + e * P.pow x n) = -(c * e * P.pow x n) by linear_combination -hcd]
      at this
  refine ⟨⟨⟨hp, hD⟩, Or.inl hn⟩, ?_⟩
  have hL := lc.hasDerivAt_pow (e := -(c * e)) (s := 1) K hp.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hp.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds,
    show 1 - -(c * e * P.pow t n) = c * (d + e * P.pow t n) by linear_combination -hcd] at hL
  refine ((hL.mul_const n⁻¹).fun_neg).congr_deriv ?_
  field_simp

theorem rubi03_03Rule003LogOfBinomialOverXClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule003LogOfBinomialOverXClosedForm.heads rubi03_03Rule003LogOfBinomialOverXClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi03_03Rule003LogOfBinomialOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_03Rule003LogOfBinomialOverXClosedForm` over ℂ, off the branch cuts. -/
theorem rubi03_03Rule003LogOfBinomialOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule003LogOfBinomialOverXClosedForm.heads rubi03_03Rule003LogOfBinomialOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) polyLog_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_03Rule003LogOfBinomialOverXClosedForm])
      have he' := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi03_03Rule003LogOfBinomialOverXClosedForm])
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_03Rule003LogOfBinomialOverXClosedForm])
      exact ((((((HasNonzeroDerivativeNear.var t).pow hn (by simpa [evalWithPowers] using (pow_defined_of_definedWithPowers (n := "n") (.var "x") (by decide) (hF _ (by decide))))).const_mul
        he').const_add (env "d")).const_mul hc).congr fun v => by simp [evalWithPowers, PowerExtension.complexWithHeads]))
    fun E hE => rubi03_03Rule003LogOfBinomialOverXClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (PolyLogDerivativeLaws.complex_away_from_log_cut hE) (InterpretationLaws.complex_away_from_log_cut E).alg one_sub_mem_polyLogPlane

end

end OSR.Rubi
