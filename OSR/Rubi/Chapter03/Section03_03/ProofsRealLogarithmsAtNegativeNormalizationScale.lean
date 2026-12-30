module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Undefined normalized residuals on the real source -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def sample018 (s : String) : ℝ :=
  if s = "f" then -1 else 1

/-- The printed source tests, without the added positive-scale guard. -/
def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule := { rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted"
  legacyId := none
  conditions := [.ge (.int (0)) (.var "f")] }

def rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x=2` with `f=-1`, the source is regular but the normalized residual takes a fractional power of a negative base. -/
theorem rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real : ¬ rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted
  intro h
  let E : HeadInterpretation ℝ := .none
  have hold := h.2 E (by simp [HeadInterpretation.Admits, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample018 2 ?_ ?_
    ("I1", r.integrals[0]!.2) (by simp [r, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting]) ?_ hold
  · intro c hc
    simp only [r, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      real_defined [sample018, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
        intValue_zero, intValue_one]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v ^ 2 := by nlinarith
    have hq : 0 < 1 + v := by linarith
    real_defined [r, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, sample018, Function.update, hv0, hp, hq,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, (Real.sqrt_pos.2 hp).ne',
      (Real.sqrt_pos.2 hq).ne', intValue_two, hp.le, hq.le, hv.le, abs_of_pos hv0]
  · have hhalf : ∀ k : ℤ, (1/2 : ℝ) ≠ ↑k := fun k h => OSR.Toolkit.real_half_ne_intCast k (by simpa [one_div] using h)
    real_defined [r, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewritingAsPrinted, rubi03_03Rule018LinearInLogOfLinearPowerOverSqrtQuadraticBinomialRewriting, sample018, Function.update, hhalf,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, intValue_two]

private def sample019 (s : String) : ℝ :=
  if s = "f1" then -1 else 1

/-- The printed source tests, without the added positive-scale guard. -/
def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule := { rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted"
  legacyId := none
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int (0))] }

def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x=2` with `f1=-1`, the source is regular but the normalized residual takes a fractional power of a negative base. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real : ¬ rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads .real := by
  let r := rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted
  intro h
  let E : HeadInterpretation ℝ := .none
  have hold := h.2 E (by simp [HeadInterpretation.Admits, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample019 2 ?_ ?_
    ("I1", r.integrals[0]!.2) (by simp [r, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting]) ?_ hold
  · intro c hc
    simp only [r, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      real_defined [sample019, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
        intValue_zero, intValue_one]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v := by nlinarith
    have hq : 0 < 1 + v := by linarith
    real_defined [r, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting, sample019, Function.update, hv0, hp, hq,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, (Real.sqrt_pos.2 hp).ne',
      (Real.sqrt_pos.2 hq).ne', intValue_two, hp.le, hq.le, hv.le, abs_of_pos hv0]
  · have hhalf : ∀ k : ℤ, (1/2 : ℝ) ≠ ↑k := fun k h => OSR.Toolkit.real_half_ne_intCast k (by simpa [one_div] using h)
    real_defined [r, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting, sample019, Function.update, hhalf,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, intValue_two]

end OSR.Rubi
