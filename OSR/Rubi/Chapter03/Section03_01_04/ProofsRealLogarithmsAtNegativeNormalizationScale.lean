module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Undefined normalized residuals on the real source -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def sample021 (s : String) : ℝ :=
  if s = "d1" then -1 else if s = "q" then 1/2 else 1

/-- The printed source tests, without the added positive-scale guard. -/
def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted : CalculusRule := { rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted"
  legacyId := none
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int (0)),
      .int (.var "m"),
      .int (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))))] }

def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x=2` with `d1=-1`, the source is regular but the normalized residual takes a fractional power of a negative base. -/
theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted_not_holds_real : ¬ rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted.heads .real := by
  let r := rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted
  intro h
  let E : HeadInterpretation ℝ := .none
  have hold := h.2 E (by simp [HeadInterpretation.Admits, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample021 2 ?_ ?_
    ("I1", r.integrals[0]!.2) (by simp [r, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]) ?_ hold
  · intro c hc
    simp only [r, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      real_defined [sample021, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
        intValue_zero, intValue_one]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v := by nlinarith
    have hq : 0 < 1 + v := by linarith
    real_defined [r, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting, sample021, Function.update, hv0, hp, hq,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, (Real.sqrt_pos.2 hp).ne',
      (Real.sqrt_pos.2 hq).ne', intValue_two, hp.le, hq.le, hv.le, abs_of_pos hv0]
  · have hhalf : ∀ k : ℤ, (1/2 : ℝ) ≠ ↑k := fun k h => OSR.Toolkit.real_half_ne_intCast k (by simpa [one_div] using h)
    real_defined [r, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting, sample021, Function.update, hhalf,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, intValue_two]

private def sample020 (s : String) : ℝ :=
  if s = "d" then -1 else if s = "q" then 1/2 else if s = "m" then 2 else 1

/-- The printed source tests, without the added positive-scale guard. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted : CalculusRule := { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted"
  legacyId := none
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int (2)) (.int (-1)))),
      .int (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1))))),
      .ge (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (-2)),
      .ge (.int (0)) (.var "d")] }

def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x=2` with `d=-1`, the source is regular but the normalized residual takes a fractional power of a negative base. -/
theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted_not_holds_real : ¬ rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted.heads .real := by
  let r := rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted
  intro h
  let E : HeadInterpretation ℝ := .none
  have hold := h.2 E (by simp [HeadInterpretation.Admits, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample020 2 ?_ ?_
    ("I1", r.integrals[0]!.2) (by simp [r, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]) ?_ hold
  · intro c hc
    simp only [r, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      real_defined [sample020, FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
        intValue_zero, intValue_one]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
    change (1 : ℝ) < v at hv
    have hv0 : 0 < v := by linarith
    have hp : 0 < -1 + v ^ 2 := by nlinarith
    have hq : 0 < 1 + v := by linarith
    real_defined [r, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, sample020, Function.update, hv0, hp, hq,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, (Real.sqrt_pos.2 hp).ne',
      (Real.sqrt_pos.2 hq).ne', intValue_two, hp.le, hq.le, hv.le, abs_of_pos hv0]
  · have hhalf : ∀ k : ℤ, (1/2 : ℝ) ≠ ↑k := fun k h => OSR.Toolkit.real_half_ne_intCast k (by simpa [one_div] using h)
    real_defined [r, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingAsPrinted, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, sample020, Function.update, hhalf,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.rpow_one, Real.rpow_two, intValue_two]

/-- The release selectors require nonintegral `m`, `f≤0` and `r=m+1`. -/
def Section03_01_04.printedNegativeScaleSelectors : List Condition :=
  [.eq (.var "m") (.app2 .add (.var "r") (.int (-1))),
    .int (.var "p"), .gt (.var "p") (.int 0), .nint (.var "m"), .ge (.int 0) (.var "f")]

/-- A defined `x^r` forces `x>0` at these orders, and then `(f x)^m` has no real value. -/
theorem Section03_01_04.no_source_of_written_negative_scale {f m r x : ℝ}
    (horder : m = r - 1) (hm : ¬ ∃ k : ℤ, m = ↑k) (hf : f ≤ 0)
    (hx : PowerExtension.real.powDefined x r) : ¬ PowerExtension.real.powDefined (f * x) m := by
  have hr : ¬ ∃ k : ℤ, r = ↑k := by
    rintro ⟨k, hk⟩
    apply hm
    refine ⟨k-1, ?_⟩
    rw [horder, hk, Int.cast_sub, Int.cast_one]
  have hxpos := hx.resolve_right (fun h => hr h.2)
  intro hs
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hf hxpos.le))
    (hs.resolve_right (fun h => hm h.2))

/-- The release selectors do not admit even one defined real source point. -/
theorem Section03_01_04.no_defined_source_of_printed_negative_scale (env : String → ℝ) (t : ℝ)
    (hc : ∀ c ∈ printedNegativeScaleSelectors, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) :
    ¬ DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t)
      rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body := by
  intro hs
  have he := hc (.eq (.var "m") (.app2 .add (.var "r") (.int (-1)))) List.mem_cons_self
  have hm := hc (.nint (.var "m")) (by simp [printedNegativeScaleSelectors])
  have hf := hc (.ge (.int 0) (.var "f")) (by simp [printedNegativeScaleSelectors])
  have he' : env "m" = env "r" - 1 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, sub_eq_add_neg] using he
  have hm' : ¬ ∃ k : ℤ, env "m" = ↑k := by
    rintro ⟨k, hk⟩
    exact hm.2 ⟨k, (intValue?_eq_some_iff _ _).2 hk⟩
  have hf' : env "f" ≤ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, le_iff_lt_or_eq, eq_comm] using hf
  simp [rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, DefinedWithPowers, evalWithPowers, Function.update, Expr.closed] at hs
  exact Section03_01_04.no_source_of_written_negative_scale he' hm' hf' hs.1.2.1 hs.1.1

end OSR.Rubi
