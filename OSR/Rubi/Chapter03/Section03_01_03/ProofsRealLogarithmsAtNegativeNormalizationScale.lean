module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Undefined normalized residuals on the real source -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def sample018 (s : String) : ℝ :=
  if s = "d1" then -1 else 1

/-- The printed source tests, without the added positive-scale guard. -/
def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted : CalculusRule := { rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted"
  legacyId := none
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int (0))] }

def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x=2` with `d1=-1`, the source is regular but the normalized residual takes a fractional power of a negative base. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted_not_holds_real : ¬ rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads .real := by
  let r := rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted
  intro h
  let E : HeadInterpretation ℝ := .none
  have hold := h.2 E (by simp [HeadInterpretation.Admits, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample018 2 ?_ ?_
    ("I1", r.integrals[0]!.2) (by simp [r, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting]) ?_ hold
  · intro c hc
    simp only [r, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl ;
      real_defined [sample018, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
        intValue_zero, intValue_one]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v := by nlinarith
    have hq : 0 < 1 + v := by linarith
    real_defined [r, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting, sample018, Function.update, hv0, hp, hq,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, (Real.sqrt_pos.2 hp).ne',
      (Real.sqrt_pos.2 hq).ne', intValue_two, hp.le, hq.le, hv.le, abs_of_pos hv0]
  · have hhalf : ∀ k : ℤ, (1/2 : ℝ) ≠ ↑k := fun k h => OSR.Toolkit.real_half_ne_intCast k (by simpa [one_div] using h)
    real_defined [r, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingAsPrinted, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting, sample018, Function.update, hhalf,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, intValue_two]

end OSR.Rubi
