module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRule004
public import OSR.Toolkit.LogIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi03_01_01Rule004OneOverLogClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : LogarithmIntegralDerivativeLaws I G D)
    (hln : ∀ z, I.lnDefined z → I.ln z ≠ 0 → z ∈ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_01_01Rule004OneOverLogClosedForm.conditions rubi03_01_01Rule004OneOverLogClosedForm.body rubi03_01_01Rule004OneOverLogClosedForm.result := by
  intro env hcs t hF
  simp [rubi03_01_01Rule004OneOverLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c at *
  obtain ⟨hl, h0⟩ := hF
  have hD : ∀ᶠ v in 𝓝 t, c * v ∈ D := (hl.and h0).mono fun v hv =>
    hln _ hv.1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2)
  have hc : c ≠ 0 := left_ne_zero_of_mul (lc.ln _ hD.self_of_nhds).2.2.2
  refine ⟨by simp [hD, hc], ?_⟩
  refine (((lc.deriv _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul c)).mul_const
    c⁻¹).congr_deriv ?_
  field_simp

theorem rubi03_01_01Rule004OneOverLogClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule004OneOverLogClosedForm.heads rubi03_01_01Rule004OneOverLogClosedForm .real :=
  ⟨logIntegral_allHeadsHaveMeaning_real, fun E hE => rubi03_01_01Rule004OneOverLogClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (LogarithmIntegralDerivativeLaws.real hE) fun z hz h0 => ⟨hz, fun h1 => h0 (by rw [h1]; exact Real.log_one)⟩⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_01_01Rule004OneOverLogClosedForm` over ℂ, off the branch cuts. -/
theorem rubi03_01_01Rule004OneOverLogClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule004OneOverLogClosedForm.heads rubi03_01_01Rule004OneOverLogClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨logIntegral_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · change BranchCutsAreThin _ _ "x" rubi03_01_01Rule004OneOverLogClosedForm.conditions rubi03_01_01Rule004OneOverLogClosedForm.body _
    refine BranchCutsAreThin.cons (branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => ?_)
      (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
    · obtain rfl := List.mem_singleton.1 he
      exact ((HasNonzeroDerivativeNear.var t).const_mul (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_01_01Rule004OneOverLogClosedForm]))).congr fun v => by
        simp [evalWithPowers]
    · obtain rfl := List.mem_singleton.1 he
      have h1 := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
      have h2 : ∀ᶠ v in 𝓝 t, env "c" * v ∈ Complex.slitPlane := h1.mono fun v hv => by
        simpa [evalWithPowers] using (hv.2 _ (List.mem_singleton.2 rfl)).2
      refine ⟨h2.mono fun v hv => ⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
      · simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using Complex.slitPlane_ne_zero hv
      · refine (((HasNonzeroDerivativeNear.var t).const_mul (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_01_01Rule004OneOverLogClosedForm]))).comp
          (g := Complex.log) (g' := fun z => z⁻¹) (h2.mono fun v hv =>
            ⟨Complex.hasDerivAt_log hv, inv_ne_zero (Complex.slitPlane_ne_zero hv)⟩)).congr
          fun v => by simp [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi03_01_01Rule004OneOverLogClosedForm.conditions (undefinedOnBranchCutsOf rubi03_01_01Rule004OneOverLogClosedForm.body _) rubi03_01_01Rule004OneOverLogClosedForm.result
    refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_
    have lc := LogarithmIntegralDerivativeLaws.complex hE
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_01_01Rule004OneOverLogClosedForm])
    have hD : ∀ᶠ v in 𝓝 t, env "c" * v ∈ {z | z ∈ Complex.slitPlane ∧
        Complex.log z ∈ Complex.slitPlane} := hF.mono fun v hv => by
      have h1 := hv.2 (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (by simp [rubi03_01_01Rule004OneOverLogClosedForm])
      have h2 := hv.2 (.app2 .mul (.var "c") (.var "x")) (by simp [rubi03_01_01Rule004OneOverLogClosedForm])
      exact ⟨by simpa [evalWithPowers] using h2.2, by
        simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using h1.2⟩
    refine ⟨hD.mono fun v hv => ?_, ?_⟩
    · simpa [rubi03_01_01Rule004OneOverLogClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.dom, hc] using hv
    · refine (((lc.deriv _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul
        (env "c"))).mul_const (env "c")⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq
          (.of_forall fun v => ?_)
      · simp [rubi03_01_01Rule004OneOverLogClosedForm, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one, mul_assoc, hc]
      · simp [rubi03_01_01Rule004OneOverLogClosedForm, evalWithPowers, evalArgumentsWithPowers, lc.head, PowerExtension.complexWithHeads, Complex.cpow_neg_one]

end

end OSR.Rubi
