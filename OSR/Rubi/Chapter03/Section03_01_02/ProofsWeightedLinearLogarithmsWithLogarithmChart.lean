module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules003To004OfXPowerAndLinearInLogOfXPowerInClosedForm
public import OSR.Rubi.Chapter03.Section03_01_02.ProofsWeightedLogarithmPowerOrders
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Weighted linear logarithms, with no selection tests on the complex logarithm chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def weightedLogDivisor : Condition :=
  .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)

def weightedLogBalance : Condition :=
  .eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0)

def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart : CalculusRule :=
  { rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate with
    id := "integration.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart"
    conditions := [weightedLogDivisor, weightedLogBalance, weightedLogChart]
    offCutComplex := [weightedLogArgument] }

def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads : List HeadSemantics := []

def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart : CalculusRule :=
  { rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate with
    id := "integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart"
    conditions := [weightedLogDivisor, weightedLogChart]
    offCutComplex := [weightedLogArgument] }

def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads : List HeadSemantics := []

private theorem linear_weighted_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body [weightedLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
    hF.mono fun _ h => h.2.2.2.1.2.2.2.resolve_left (by simp [Expr.closed])
  have harg : ∀ᶠ v in 𝓝 t, (env "c" * v ^ env "n") ≠ 0 := hF.mono fun _ h => h.2.2.2.2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) weightedLogArgument = env "c" * v ^ env "n" := by
    intro v
    simp [weightedLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem weighted_linear_log_primitive (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    let r := rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate
    AntiderivativeHoldsForAllExponents I P r.x [weightedLogDivisor] r.body r.result := by
  dsimp only
  intro env hc t hF
  simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, weightedLogDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n at *
  obtain ⟨hd, hm⟩ := hc
  have h2 : P.pow (m + 1) 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero _ hm
  obtain ⟨hD, hx, hl⟩ := hF
  have hshift := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨⟨⟨⟨hshift, hx, hl⟩, Or.inl ⟨hd, hm⟩⟩, hshift, Or.inl ⟨hd, h2⟩⟩, ?_⟩
  have hU := deriv_add_ln_pow K L a b hx.self_of_nhds hl.self_of_nhds
  have hW := K.hasDerivAt_const_mul_pow_div hshift.self_of_nhds
  simp only [K.pow_neg_one, K.pow_two]
  refine hasDerivAt_congr_of_forall_eq
    (((hW.fun_mul hU).mul_const (d * (m + 1))⁻¹).add
      ((hW.const_mul (-(b * n))).mul_const (d * (m + 1) ^ 2)⁻¹)) ?_ ?_
  · intro v
    simp only [Pi.add_apply]
    ring
  · have hdt := K.ne_zero _ _ hD.self_of_nhds
    have ht := right_ne_zero_of_mul hdt
    rw [K.pow_add_one _ hdt]
    field_simp
    ring

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_holds_off_all_cuts :
    rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.HoldsOffAllCutsWithHeads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads])
  · refine fun E _ => linear_weighted_log_cut_thin E _ fun env h => ?_
    have hc := h weightedLogChart (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart])
    simp [weightedLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed] at hc
    refine hc.imp_right fun h => ?_
    rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
    · exact hs
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim
  · intro E _ env hc
    exact rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws _ _
      (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by
        intro c hm
        have hd := hc weightedLogDivisor (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart])
        have hb := hc weightedLogBalance (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart])
        simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate] at hm
        rcases hm with rfl | rfl | rfl
        · simp [weightedLogDivisor, ConditionHoldsWithPowers, evalWithPowers,
            ne_eq, ← eq_neg_iff_add_eq_zero] at hd
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd.2.2.2
        · exact hb
        · exact hd)

open OSR.Calculus in
/-- `rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads]) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_holds_off_all_cuts

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_holds_off_all_cuts :
    rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.HoldsOffAllCutsWithHeads rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads])
  · refine fun E _ => linear_weighted_log_cut_thin E _ fun env h => ?_
    have hc := h weightedLogChart (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart])
    simp [weightedLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed] at hc
    refine hc.imp_right fun h => ?_
    rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
    · exact hs
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim
  · intro E _ env hc
    exact weighted_linear_log_primitive
      (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E) env (fun c hm => by
        obtain rfl := List.mem_singleton.1 hm
        exact hc _ (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart]))

open OSR.Calculus in
/-- `rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.withConstantsOffCut with id := "integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart.heads]) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormWithLogarithmChart_holds_off_all_cuts

end OSR.Rubi
