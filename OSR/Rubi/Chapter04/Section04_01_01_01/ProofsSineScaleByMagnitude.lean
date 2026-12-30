module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.SeparatePowerMagnitude
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer Filter Topology
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

abbrev scaledSinePhase : Expr := .app1 .sin (add (v "c") (mul (v "d") (v "x")))

/-- Pull out only the positive magnitude of the scale and keep its phase in the residual formula. -/
def rubi04_01_01_01Rule010SinPowerRewritingByMagnitude : CalculusRule :=
  { rubi04_01_01_01Rule010SinPowerRewriting with
    id := rubi04_01_01_01Rule010SinPowerRewriting.id ++ "ByMagnitude"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
    conditions := []
    result := mul (.pow (magnitude (v "b")) (v "n")) (v "I1")
    integrals := [("I1", normalized (v "b") scaledSinePhase (v "n"))] }

private theorem sine_magnitude_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.conditions rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.body rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.result rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_01_01_01Rule010SinPowerRewritingByMagnitude, rubi04_01_01_01Rule010SinPowerRewriting, scaledSinePhase, normalized, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S ht
  exact ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "b")) (env "n"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨S.absDefined _, h0⟩, hp⟩, ⟨S.absDefined _, hb⟩⟩,
    ⟨S.absDefined _, ha⟩, by rw [zero_add, he]⟩

theorem rubi04_01_01_01Rule010SinPowerRewritingByMagnitude_holds_complex : rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (sine_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex)

theorem rubi04_01_01_01Rule010SinPowerRewritingByMagnitude_holds_real : rubi04_01_01_01Rule010SinPowerRewritingByMagnitude.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (sine_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real)

private def negativeSinePhaseWitness (s : String) : ℂ :=
  if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 1

private theorem negative_sine_sample (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_01_01Rule010SinPowerRewriting negativeSinePhaseWitness 0 := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [rubi04_01_01_01Rule010SinPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, negativeSinePhaseWitness, intValue?_eq_some_iff]
  · have hc : Continuous (fun v : ℂ => -Complex.sin (-1 + v)) := by fun_prop
    have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    have hs' : (Real.sin 1 : ℂ) = Complex.sin 1 := by simp
    have h0 : (-Complex.sin (-1 + 0)) ∈ Complex.slitPlane := by
      rw [add_zero, Complex.sin_neg, neg_neg, ← hs', Complex.ofReal_mem_slitPlane]
      exact hs
    filter_upwards [hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h0)] with v hv
    simp [rubi04_01_01_01Rule010SinPowerRewriting, CoverageReading.complex, HasValueOffCuts, evalWithPowers, Expr.variesWith,
      Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      PrincipalDomain.complex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, PowerExtension.complex, negativeSinePhaseWitness]
    exact Or.inl hv

/-- At `b=c=-1, d=1, n=1/2, x=0` the source radicand is positive,
but the moving residual radicand lies on the principal power cut. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_not_holds_complex_on_full_source : ¬ rubi04_01_01_01Rule010SinPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  have hs := negative_sine_sample .none
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi04_01_01_01Rule010SinPowerRewriting) rfl negativeSinePhaseWitness 0
    hs.1 hs.2 ("I1", rubi04_01_01_01Rule010SinPowerRewriting.integrals[0]!.2) (by simp [rubi04_01_01_01Rule010SinPowerRewriting]) ?_ h
  have hhs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hx : (Real.sin 1 : ℂ) = Complex.sin 1 := by simp
  simp [CoverageReading.complex, rubi04_01_01_01Rule010SinPowerRewriting, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, negativeSinePhaseWitness]
  rw [← hx]
  simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, ne_eq, not_or, not_lt, not_not, and_true]
  exact ⟨by linarith, fun _ k hk => complex_half_ne_intCast k hk⟩

theorem rubi04_01_01_01Rule010SinPowerRewriting_covered_by_variants_complex :
    rubi04_01_01_01Rule010SinPowerRewriting.CoveredByVariants [] [rubi04_01_01_01Rule010SinPowerRewritingByMagnitude] .complex := by
  refine ⟨by simp, by decide, ⟨HeadInterpretation.none, negativeSinePhaseWitness, 0, by simp [HeadInterpretation.Admits], negative_sine_sample _⟩, ?_⟩
  intro E _ env t ht
  exact ⟨rubi04_01_01_01Rule010SinPowerRewritingByMagnitude, List.mem_singleton_self _, ⟨by simp [rubi04_01_01_01Rule010SinPowerRewritingByMagnitude], ht.2⟩⟩

theorem rubi04_01_01_01Rule010SinPowerRewriting_covered_by_variants_real :
    rubi04_01_01_01Rule010SinPowerRewriting.CoveredByVariants [] [rubi04_01_01_01Rule010SinPowerRewritingByMagnitude] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E : HeadInterpretation ℝ := .none
    let env : String → ℝ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 1
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro C hC
      simp only [rubi04_01_01_01Rule010SinPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;>
        norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, env, intValue?_eq_some_iff]
    · have hp : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
      have c : Continuous (fun v : ℝ => -Real.sin (-1 + v)) := by fun_prop
      filter_upwards [c.continuousAt.eventually_const_lt (show 0 < -Real.sin (-1 + 0) by simpa using hp)] with v hv
      simp [env, rubi04_01_01_01Rule010SinPowerRewriting, CoverageReading.real, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, PowerExtension.real]
      exact Or.inl (neg_pos.mp hv)
  · intro E _ env t ht
    exact ⟨rubi04_01_01_01Rule010SinPowerRewritingByMagnitude, List.mem_singleton_self _, ⟨by simp [rubi04_01_01_01Rule010SinPowerRewritingByMagnitude], ht.2⟩⟩

end OSR.Rubi
