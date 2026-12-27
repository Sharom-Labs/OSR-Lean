module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule005
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md)

The logarithm integrand is the derivative of a dilogarithm (`PolyLogDerivativeLaws`, in
`OSR.Toolkit.PolyLog`).  Over ℂ the integrand is also defined where the argument of its logarithm is on the branch cut of
`ln`, and there `PolyLog` is not defined; so the proof is over ℝ only. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi03_01_03Rule005LogOverLinearClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D)
    (G : LogDerivativeLaws I) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_01_03Rule005LogOverLinearClosedForm.conditions rubi03_01_03Rule005LogOverLinearClosedForm.body
      rubi03_01_03Rule005LogOverLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi03_01_03Rule005LogOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e at *
  obtain rfl : e = -(c * d) := by linear_combination hcs.1
  obtain ⟨hl, hE⟩ := hF
  have hD : ∀ᶠ x in 𝓝 t, 1 + -(c * x) ∈ D := hl.mono fun x hx => by
    simpa [sub_eq_add_neg] using hlD _ hx
  have hv := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hu : 1 + -(c * t) ≠ 0 := fun h => hv (by linear_combination d * h)
  have hd : d ≠ 0 := fun h => hv (by rw [h]; ring)
  have hct := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hct
  refine ⟨⟨Or.inl (neg_ne_zero.2 (mul_ne_zero hc hd)), hD⟩, ?_⟩
  have hf : HasDerivAt (fun v => 1 + -(c * v)) (-c) t := by
    simpa using (((hasDerivAt_id t).const_mul c).fun_neg).const_add 1
  have hL := lc.hasDerivAt_const_mul_comp (g := fun v => 1 + -(c * v)) (c := 1) (s := 1)
    (by simpa using hD.self_of_nhds) hu hf
  simp only [one_mul] at hL
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds,
    show 1 - (1 + -(c * t)) = c * t by ring] at hL
  refine ((hL.const_mul (-(c * d))⁻¹).fun_neg).congr_deriv ?_
  have hv' : d + -(c * d) * t = d * (1 + -(c * t)) := by ring
  rw [hv']
  field_simp

theorem rubi03_01_03Rule005LogOverLinearClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule005LogOverLinearClosedForm.heads rubi03_01_03Rule005LogOverLinearClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi03_01_03Rule005LogOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE) (LogDerivativeLaws.real_with_heads E)
    (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_01_03Rule005LogOverLinearClosedForm` over ℂ, off the branch cuts. -/
theorem rubi03_01_03Rule005LogOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule005LogOverLinearClosedForm.heads rubi03_01_03Rule005LogOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) polyLog_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_01_03Rule005LogOverLinearClosedForm])
      exact ((HasNonzeroDerivativeNear.var t).const_mul hc).congr fun v => by simp [evalWithPowers, PowerExtension.complexWithHeads])
    fun E hE => rubi03_01_03Rule005LogOverLinearClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (PolyLogDerivativeLaws.complex_away_from_log_cut hE) (LogDerivativeLaws.complex_away_from_log_cut E)
      one_sub_mem_polyLogPlane

end

end OSR.Rubi
