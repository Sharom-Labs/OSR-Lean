module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules006To021
public import OSR.Toolkit.MonomialLogCut
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules006To013OfPowerOfLinearInLogOfXPowerByReduction
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Logarithm powers over reciprocal binomial weights

The logarithm may be constant. Over the reals, local definedness of both
powers suffices for the scale split. Over the complex numbers, the split
retains its branch condition and the logarithms use their slit charts.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .or (.int (.var "m")) (.gt (.var "f") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads])
    (fun E _ => by
      refine branchCutsAreThin_cons (monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
        monomial_log_chart_slit E env (hc _ (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart]))) ?_
      · simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, DefinedWithPowers, evalWithPowers,
          PowerExtension.complexWithHeads] at h
        exact ⟨by tauto, by tauto⟩
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF z hz => ?_
      obtain rfl := List.mem_singleton.mp hz
      have hF := hF.mono fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3, -⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hd, he, hr, -⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

open OSR.Calculus in
/-- `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads]) rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts


def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors.heads .real :=
  ⟨rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm_holds_real.1, fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow (v : ℝ) (h : (PowerExtension.realWithHeads E).powDefined (f * v) (r + -1))
        (h' : (PowerExtension.realWithHeads E).powDefined v r) := by
      have hs : (PowerExtension.realWithHeads E).powDefined v (r + -1) := by
        simpa using K.shift_defined v r (-1) h'
      have hf : (∃ k : ℤ, r + -1 = k) ∨ 0 < f := by
        by_cases hm : ∃ k : ℤ, r + -1 = k
        · exact Or.inl hm
        · exact Or.inr (pos_of_mul_pos_left (base_pos_real hm h) (base_pos_real hm hs).le)
      exact M.mul_base f v (r + -1) hf h hs
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩


def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05 with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .or (.int (.var "m")) (.gt (.var "f") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads .complex :=
  rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.heads]) rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_holds_off_all_cuts

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.heads .real :=
  rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealFormWithWrittenDivisors_holds_real

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .or (.int (.var "m")) (.gt (.var "f") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads])
    (fun E _ => by
      refine branchCutsAreThin_cons (monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
        monomial_log_chart_slit E env (hc _ (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart]))) ?_
      · simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, DefinedWithPowers, evalWithPowers,
          PowerExtension.complexWithHeads] at h
        exact ⟨by tauto, by tauto⟩
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF z hz => ?_
      obtain rfl := List.mem_singleton.mp hz
      have hF := hF.mono fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3, -⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hd, he, hr, -⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

open OSR.Calculus in
/-- `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads]) rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart_holds_off_all_cuts


def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors.heads .real :=
  ⟨rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm_holds_real.1, fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow (v : ℝ) (h : (PowerExtension.realWithHeads E).powDefined (f * v) (r + -1))
        (h' : (PowerExtension.realWithHeads E).powDefined v r) := by
      have hs : (PowerExtension.realWithHeads E).powDefined v (r + -1) := by
        simpa using K.shift_defined v r (-1) h'
      have hf : (∃ k : ℤ, r + -1 = k) ∨ 0 < f := by
        by_cases hm : ∃ k : ℤ, r + -1 = k
        · exact Or.inl hm
        · exact Or.inr (pos_of_mul_pos_left (base_pos_real hm h) (base_pos_real hm hs).le)
      exact M.mul_base f v (r + -1) hf h hs
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩


def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5 with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .or (.int (.var "m")) (.gt (.var "f") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads .complex :=
  rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyWithConstantOrMovingLogChart_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart.heads, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.heads]) rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5WithConstantOrMovingLogChart_holds_off_all_cuts

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm with
    id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm.heads

theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealFormWithWrittenDivisors.heads .real :=
  rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealFormWithWrittenDivisors_holds_real

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction with
    id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads])
    (fun E _ => by
      refine branchCutsAreThin_cons (monomial_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
        monomial_log_chart_slit E env (hc _ (by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart]))) ?_
      · simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, DefinedWithPowers, evalWithPowers,
          PowerExtension.complexWithHeads] at h
        exact ⟨by tauto, by tauto⟩
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF z hz => ?_
      obtain rfl := List.mem_singleton.mp hz
      have hF := hF.mono fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨h1, h2, h3, -⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl ⟨h2, (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ h⟩⟩, hasNonzeroDerivativeNear_one_add_inv_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hd, he, hr, -⟩ := hcs
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (powerAwayFromLogCut E).pow v r = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (d + e * (powerAwayFromLogCut E).pow v r)) (-1)) →
      v * (d + e * (powerAwayFromLogCut E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h =>
        ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.1.2.2)
      have ht := K.ne_zero _ _ h.1.2.1
      have hT := M.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (powerAwayFromLogCut E).pow v r)⁻¹) (-(d * r * (e * (powerAwayFromLogCut E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]

open OSR.Calculus in
/-- `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart.heads, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads]) rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts


def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm with
    id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors.heads .real :=
  ⟨rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm_holds_real.1, fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, w ≠ 0 → d + e * w ≠ 0 → 1 + d * (e * w)⁻¹ ≠ 0 := fun w h0 h h2 => h (by
      have h3 : (1 + d * (e * w)⁻¹) * (e * w) = d + e * w := by
        field_simp
        ring
      rw [← h3, h2, zero_mul])
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (PowerExtension.realWithHeads E).pow v r = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (d + e * (PowerExtension.realWithHeads E).pow v r)) (-1)) →
      v * (d + e * (PowerExtension.realWithHeads E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
        ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.2.2)
      have ht := K.ne_zero _ _ h.2.1
      have hT := M.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (PowerExtension.realWithHeads E).pow v r)⁻¹) (-(d * r * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ ≠ 0 := hy _ hT h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]⟩


def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart : CalculusRule :=
  { rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05 with
    id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0), monomialLogChart]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads : List HeadSemantics := rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_holds_off_all_cuts :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.HoldsOffAllCutsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads .complex :=
  rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionWithConstantOrMovingLogChart_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.withConstantsOffCut with id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart.heads, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.heads]) rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05WithConstantOrMovingLogChart_holds_off_all_cuts

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors : CalculusRule :=
  { rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm with
    id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "r") (.int 0)]
    description := "Reduce the logarithm power over a reciprocal binomial weight, allowing a constant logarithm" }

def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.heads : List HeadSemantics := rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm.heads

theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors_holds_real :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealFormWithWrittenDivisors.heads .real :=
  rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealFormWithWrittenDivisors_holds_real

end OSR.Rubi
