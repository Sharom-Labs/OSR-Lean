module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Toolkit.AffinePowerLogCut
public import OSR.Toolkit.OppositeRoots
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmLinear
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Affine logarithms: differentiate by parts without nonzero log orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart : CalculusRule := { rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction with
    id := "integration.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.conditions rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.body rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.result rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "n" = n, env "p" = p at *
  have h := hF.self_of_nhds
  have or2 : ∀ v, (¬f + g * v = 0 ∨ P.powDefined ((f + g * v) ^ 2) (-1)) → f + g * v ≠ 0 := fun v h =>
    h.elim id fun h h0 => K.ne_zero _ _ h (by rw [h0]; ring)
  have shift : ∀ v, P.powDefined v p → P.powDefined v (p + -1) := fun v hv => by
    simpa using K.shift_defined _ _ (-1) hv
  refine ⟨hF.mono fun v w => ⟨⟨w.1.1, shift _ w.1.2⟩, .inl (or2 v w.2)⟩, fun Φ hΦ =>
    ⟨hF.mono fun v w => ⟨⟨w.1, .inl ⟨hcs.1, or2 v w.2⟩⟩, .inl hcs.1⟩, ?_⟩⟩
  have hu := K.ne_zero _ _ h.1.1.1
  have hv := or2 t h.2
  have hS := hasDerivAt_pow_of_hasDerivAt K (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2) h.1.2
  have hU := K.ne_zero _ _ h.1.2
  have hk : e * f + -(d * g) ≠ 0 := hcs.1
  refine ((((((hasDerivAt_id' t).const_mul e).const_add d).fun_mul hS).fun_mul
    ((((hasDerivAt_id' t).const_mul g).const_add f).const_mul (e * f + -(d * g)) |>.fun_inv
      (mul_ne_zero hk hv))).fun_add (hΦ.const_mul (b * e * n * p * (e * f + -(d * g))⁻¹)).fun_neg).congr_deriv ?_
  have hp : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + -1) =
      P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n))⁻¹ := by
    rw [← sub_eq_add_neg]
    exact (K.pow_sub_one _ hU).trans (div_eq_mul_inv _ _)
  rw [hp]
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = S at *
  generalize a + b * I.ln (c * P.pow (d + e * t) n) = V at *
  field_simp
  ring

theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_real : rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads], fun E _ => rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_off_all_cuts : rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.HoldsOffAllCutsWithHeads rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads]) (fun E _ => affine_power_log_cut_thin E (by decide)
      (by simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart]) (by simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart]))
    fun E _ => rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads

theorem rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart.heads]) rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionWithLogarithmChart_holds_off_all_cuts

def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart : CalculusRule := { rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts with
    id := "integration.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0),
    .gt (.var "f1") (.int 0),
    .gt (.var "f2") (.int 0),
    affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart] }

def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (A : InterpretationLaws I P) (L : LogDerivativeLaws I)
    (R : OppositeRoots I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.conditions rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.body rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.result rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.integrals := by
  have K := A.pow
  intro env hcs t hF Φ hΦ
  simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF hΦ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1,
    env "f2" = f2, env "g2" = g2, env "n" = n at *
  have h := hF.self_of_nhds
  have key : ∀ v, (I.rootDefined (f1 + g1 * v) 2 ∧ I.rootDefined (f2 + g2 * v) 2) ∧
      (¬I.root (f1 + g1 * v) 2 = 0 ∧ ¬I.root (f2 + g2 * v) 2 = 0 ∨
        P.powDefined (I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) (-1)) →
      (I.rootDefined (f1 * f2 + g1 * g2 * v ^ 2) 2 ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 =
        I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 ≠ 0 := fun v w => by
    have hr : I.root (f1 + g1 * v) 2 ≠ 0 ∧ I.root (f2 + g2 * v) 2 ≠ 0 :=
      w.2.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
    have h1 := R.mul f1 g1 f2 g2 v hcs.1 hcs.2.1 hcs.2.2.1 w.1.1 w.1.2 (A.ne_zero_of_root_ne_zero w.1.1 hr.1)
      (A.ne_zero_of_root_ne_zero w.1.2 hr.2)
    exact ⟨h1, h1.2 ▸ mul_ne_zero hr.1 hr.2⟩
  refine ⟨⟨hF.mono fun v w => ⟨(key v w.2).1.1, .inl (key v w.2).2⟩, hF.mono fun v w => .inl (K.ne_zero _ _ w.1.1)⟩,
    hF.mono fun v w => w.1, ?_⟩
  refine ((hΦ.1.fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_add
    (hΦ.2.const_mul (b * e * n)).fun_neg).congr_deriv ?_
  rw [(key t h.2).1.2]
  ring

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_real : rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.HoldsForAllExponentsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads],
    fun E _ => rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (OppositeRoots.realWithHeads E)⟩

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_off_all_cuts : rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.HoldsOffAllCutsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads .complex :=
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads]) (fun E _ => affine_power_log_cut_thin E (by decide)
      (by simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart]) (by simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart]))
    fun E _ => rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (OppositeRoots.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart.heads]) rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsWithLogarithmChart_holds_off_all_cuts

end OSR.Rubi
