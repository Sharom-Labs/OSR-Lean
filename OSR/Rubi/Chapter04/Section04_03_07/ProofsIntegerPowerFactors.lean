module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedIntegerPowerFactors
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.ScaledIntegerPowers

@[expose] public section

/-! # Rubi section 4.3.7: a power of an integer power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions F' rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.result rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = φ at *
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨N, rfl⟩, ⟨hdφ, φ0⟩, f0, hdk, ⟨M, rfl⟩⟩ := hc
  obtain ⟨d1, d2, d3, val⟩ := mul_pow_shift_integer_exponent L (v := I.ext.fn "u" [x]) (M := M) φ0 (show P.powDefined (b * P.pow (I.tan (e + f * x)) N) p by tauto) hz
  have W0 := L.pow.ne_zero _ _ hz
  have G0 := left_ne_zero_of_mul W0
  have B0 := L.pow.ne_zero _ _ (show P.powDefined (b * P.pow (I.tan (e + f * x)) N) p by tauto)
  have b0 := left_ne_zero_of_mul B0
  have dG := L.pow.int_defined _ N G0
  have dφ := L.pow.int_defined _ N φ0
  have g2 := FunctionHasDerivativeAt.tan L.fn (show I.tanDefined (e + f * x) by tauto) rfl
  refine ⟨?_, ?_, ?_, val⟩
  · tauto
  · tauto
  · simp only [add_zero]
    ring

theorem rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.conditions rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.body rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have φ0 : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "e", env "f"])⁻¹ ≠ 0 := inv_ne_zero (by tauto)
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).tanDefined (env "e" + env "f" * v) by tauto)
  simp only [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts] at ⊢
      tauto,
    ((hasNonzeroDerivativeNear_tangent (E := E) (a := env "e") f0 hd).const_mul φ0).congr fun v => by
      slope_values [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts]
      ring⟩

theorem rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads]) rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_07Rule002FunctionTimesTanPowerRewritingAwayFromBranchCuts]))

theorem rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm.heads rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_03_07Rule002FunctionTimesTanPowerRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  simp only [L.fn.tan_eq, L.fn.sec_eq, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  obtain ⟨⟨N, rfl⟩, hdφ, φ0⟩ := hc
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f] = φ at *
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  have g0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t))⁻¹ ≠ 0 := by
    refine base_ne_zero_of_rpow_defined (p := (N : ℝ)) ?_
    tauto
  have cG : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) t := (cS.mul (cC.inv₀ c0'))
  simp only [Real.rpow_intCast] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) ^ N) (w := fun x => ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) ^ N) (κ := b) (p := p) (t := t)
    (cG.zpow₀ N (.inl g0')) (.of_forall fun x => rfl) (by tauto)
  refine ⟨K * |φ| ^ (N * p), (hK.and (cC.eventually_ne c0')).mono fun x hx hF => ?_⟩
  obtain ⟨w1, e1⟩ := hx.1
  beta_reduce at w1 e1
  have g1 : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹ ≠ 0 := by refine base_ne_zero_of_rpow_defined (p := (N : ℝ)) ?_; tauto
  have Z0 : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹ * φ⁻¹ ≠ 0 := mul_ne_zero g1 (inv_ne_zero φ0)
  have Z1 := abs_rpow_ne Z0 (N * p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hF.1, by tauto, .inl Z0⟩
  · exact ⟨hF.2, ⟨by tauto, .inl Z0⟩, Z1⟩
  · rw [e1, abs_zpow_rpow_eq_mul_rescaled N φ0, mul_assoc, mul_assoc, mul_inv_cancel₀ Z1, mul_one]
  · rw [e1, abs_zpow_rpow_eq_mul_rescaled N φ0]
    generalize |((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) * φ⁻¹| ^ ((N : ℝ) * p) = Z
    ring

end OSR.Rubi
