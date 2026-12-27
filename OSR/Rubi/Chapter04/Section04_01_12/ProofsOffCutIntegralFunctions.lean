module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedOffCutIntegralFunctions
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Heads.CoshIntegral
import OSR.Heads.ImaginaryUnit
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Rubi section 4.1.12: CosIntegral, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.conditions rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.body rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨hF.mono fun v hv => by slope_values [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts]; exact hv.1,
    ((((HasNonzeroDerivativeNear.var t).pow (show env "n" ≠ 0 by tauto) (hF.mono fun v hv => by
      have h : (PowerExtension.complexWithHeads E).powDefined v (env "n") := hv.1
      simpa [PowerExtension.complexWithHeads] using h)).const_mul (show env "d" ≠ 0 by tauto))).congr fun v => by
        slope_values [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts]; try simp [PowerExtension.complexWithHeads]⟩

theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.heads rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.body rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have ci := Section08_04.cosIntegral_derivativeLaws_complex (fun h hh => hE h (by simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.heads] at hh ⊢; simp [hh]))
  simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "d" = d, env "n" = n at *
  obtain ⟨d0, n0⟩ := hcs
  have hn := hF.1.self_of_nhds
  have t0 := K.ne_zero _ _ hn
  have hD := K.deriv _ _ hn
  have e2 : (PowerExtension.complexWithHeads E).pow t (n - 1) = (PowerExtension.complexWithHeads E).pow t n * t⁻¹ := by
    have := K.pow_add_int t n (-1) t0
    rw [show n - 1 = n + ((-1 : ℤ) : ℂ) by push_cast; ring, this, zpow_neg_one]
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hC.2.self_of_nhds
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => d * (PowerExtension.complexWithHeads E).pow x n) t) from hG) (hD.const_mul d)
  refine ⟨⟨hC, .inl n0⟩, (hC'.mul_const n⁻¹).congr_deriv ?_⟩
  have hg' : G' * (d * (PowerExtension.complexWithHeads E).pow t n) = Complex.cos (d * (PowerExtension.complexWithHeads E).pow t n) := hg
  show _ = Complex.cos _ * t⁻¹
  rw [← hg', e2]
  field_simp

end OSR.Rubi
