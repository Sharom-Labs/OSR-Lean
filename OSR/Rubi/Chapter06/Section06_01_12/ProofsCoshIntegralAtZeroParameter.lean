module

public import OSR.Rubi.Chapter06.Section06_01_12.ProofsCoshIntegralOfAbsoluteArgument
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- If either parameter vanishes, the numerator is the constant `cosh(d)`. -/
def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter : CalculusRule :=
  { rubi06_01_12Rule020CoshOfXPowerOverXClosedForm with
    id := "integration.rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter"
    conditions := [.or (.eq (.var "d") (.int 0)) (.eq (.var "n") (.int 0))]
    result := .app2 .mul (.app1 .cosh (.var "d")) (.app1 .ln (.app1 .abs (.var "x")))
    offCutComplex := [] }

theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter_holds_real :
    rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter.HoldsForAllExponents .real := by
  intro env hc t ht
  let K := PowerDerivativeLaws.real
  simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter,
    rubi06_01_12Rule020CoshOfXPowerOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, FieldInterpretation.real, intValue_real_neg_one] at hc ht ⊢
  have hx := ht.2.mono fun _ h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  refine ⟨hx, ?_⟩
  have heq : env "d" * PowerExtension.real.pow t (env "n") = env "d" := by
    rcases hc with h | h
    · simp [h]
    · have h0 : PowerExtension.real.pow t 0 = 1 := by simpa using K.pow_int t 0
      simp [h, h0]
  simpa only [Real.log_abs, heq, mul_comm] using (Real.hasDerivAt_log hx.self_of_nhds).const_mul (Real.cosh (env "d"))

/-- The written matcher imposes only the independence of `d` and `n`. -/
def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted : CalculusRule :=
  { rubi06_01_12Rule020CoshOfXPowerOverXClosedForm with
    id := "integration.rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted"
    conditions := [] }

noncomputable def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads

theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted_covered_by_variants_real :
    rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted.CoveredByVariants
      rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted.heads
      [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter,
      rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · have hheads : AllHeadsHaveMeaning HeadSemantics.real rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads := by
      simp [AllHeadsHaveMeaning, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads, Heads.coshIntegral]
    obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hheads
    have K := PowerDerivativeLaws.realWithHeads E
    refine ⟨E, fun _ => 0, 1, hE, by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted], ?_⟩
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAsPrinted, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm,
      CoverageReading.real, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, ht, intValue_real_neg_one]
    simpa using K.int_defined t 0 ht
  · intro E _ env t ⟨_, ht⟩
    by_cases h : env "d" = 0 ∨ env "n" = 0
    · refine ⟨rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter, by simp, ?_, ht⟩
      simpa [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormAtZeroParameter, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    · have hd : env "d" ≠ 0 := fun hd => h (.inl hd)
      have hn : env "n" ≠ 0 := fun hn => h (.inr hn)
      exact ⟨rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument, by simp,
        by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument,
          rubi06_01_12Rule020CoshOfXPowerOverXClosedForm, CoverageReading.real, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers, hd, hn], ht⟩

end OSR.Rubi
