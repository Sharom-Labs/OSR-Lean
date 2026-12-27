module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.ProofsDenominatorConditions
public import OSR.Toolkit.AffinePowerLogCut
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Arbitrary log powers in affine integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions with
    id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.conditions
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.body rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.result
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, ⟨⟨hn2, hn3⟩, hn4⟩, _⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * P.pow v r) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbf.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbe.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbd.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbf0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbf0)).symm
  have hp2 : P.pow (f + g * P.pow t r) (q + 1) = P.pow (f + g * P.pow t r) q * (f + g * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize P.pow (f + g * P.pow t r) (q + 1) = W3 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize P.pow t (r + (-1)) = W6 at *
  generalize P.pow t r = W7 at *
  generalize hz3 : f + g * W7 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz4 hz6
  grind

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads])
  · intro E _
    exact affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ ((InterpretationLaws.complex_away_from_log_cut E).pow)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads]) rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_off_all_cuts

def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions with
    id := "integration.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts"
    conditions := [.ne (.app2 .mul (.int 2) (.var "m")) (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, secondaryMonomialLogChart]
    offCutComplex := [secondaryMonomialLogArgument, affinePowerLogArgument] }

def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.conditions
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.result
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  have hn1 := hcs.1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => f * P.pow v m) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).fun_pow 2).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbd.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbc.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (f * P.pow t m) = ln2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz3 hz5
  grind

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads])
  · intro E _
    refine branchCutsAreThin_cons_secondary_monomial_log (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts])) (by decide) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ ((InterpretationLaws.complex_away_from_log_cut E).pow)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts.heads]) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateWithLogarithmOrderCharts_holds_off_all_cuts

end OSR.Rubi
