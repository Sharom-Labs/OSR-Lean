module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.BasePowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Undefined scales in the written affine normalizations

A normalized residual can be undefined even where all the source factors
are positive. The witnesses keep the selector tests of the release rule.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    complex_sqrt_one, complex_sqrt_eq_zero, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real (c t : ℝ) (h : 0 < c + t) :
    ∀ᶠ v in 𝓝 t, 0 < c + v :=
  (show ContinuousAt (fun v : ℝ => c + v) t by fun_prop).eventually (lt_mem_nhds h)

private theorem affine_complex (c t : ℂ) (h : c + t ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 t, c + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => c + v) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

private theorem half_not_int : ∀ k : ℤ, ¬ (1 / 2 : ℝ) = k := by
  intro k hk
  have he : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linear_combination -2 * hk)
  omega

private theorem complex_half_not_int : ∀ k : ℤ, ¬ (1 / 2 : ℂ) = k := by
  intro k hk
  exact half_not_int k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk)

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_02Rule050TwoLinearPowersRewriting with
    id := rubi01_01_01_02Rule050TwoLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:50"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

def rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 0`, the source is regular but the written prefactor is undefined. -/
theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "m" then (1/2) else if s = "n" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    real_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h0.ne', real_root_ne_zero h0]
  · intro Φ
    real_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- At `x = 0`, the source is regular but the written prefactor is undefined. -/
theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads .complex := by
  intro h
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted
  let env : String → ℂ := fun s => if s = "m" then (1/2) else if s = "n" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · intro j hj
    simp [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting] at hj
    subst j
    rfl
  · complex_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, complex_half_not_int, Complex.ofReal_div]
  · filter_upwards [affine_complex 1 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0
    complex_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, complex_half_not_int, Complex.ofReal_div, h0, Complex.slitPlane_ne_zero h0]
  · intro Φ
    complex_defined [r, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, env, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, complex_half_not_int, Complex.ofReal_div, List.head!]

private theorem real_power_div_abs_scale {u d p : ℝ} (hd : d ≠ 0)
    (hu : PowerExtension.real.powDefined u p) :
    PowerExtension.real.powDefined (u / |d|) p ∧
      |d| ^ p * (u / |d|) ^ p = u ^ p := by
  have h := abs_pos.mpr hd
  have he : |d| * (u / |d|) = u := by field_simp
  rcases hu with hp | ⟨hn, k, hk⟩
  · have hv := div_pos hp h
    refine ⟨Or.inl hv, ?_⟩
    rw [← Real.mul_rpow h.le hv.le, he]
  · refine ⟨Or.inr ⟨div_ne_zero hn h.ne', k, hk⟩, ?_⟩
    rw [hk, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow, he]

private theorem complex_power_div_norm_scale {u d p : ℂ} (hd : d ≠ 0)
    (hu : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.powDefined (u / (‖d‖ : ℂ)) p ∧
      (‖d‖ : ℂ) ^ p * (u / (‖d‖ : ℂ)) ^ p = u ^ p := by
  have hr := norm_pos_iff.mpr hd
  have hn : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : FieldInterpretation.complex.lt 0 (‖d‖ : ℂ) := by
    simp [FieldInterpretation.complex, hr]
  have he : (‖d‖ : ℂ) * (u / (‖d‖ : ℂ)) = u := by field_simp
  rw [← he] at hu ⊢
  simp only [he]
  obtain ⟨h, e⟩ := PowerDefinedOfPositiveScaleLaw.complex.mul_pow_of_int_or_pos
    InterpretationLaws.complex.alg (Or.inr hp) hu
  exact ⟨h, by simpa only [he, PowerExtension.complex] using e.symm⟩

namespace TwoAffineSlopeMagnitudeNormalization

def affinePower (a b p : String) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))) (.var p)

def slopeMagnitude (b : String) : Expr := .app1 .abs (.var b)

def unitSlopePower (a b p : String) : Expr :=
  .pow (.app2 .div (.app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))) (slopeMagnitude b)) (.var p)

end TwoAffineSlopeMagnitudeNormalization

open TwoAffineSlopeMagnitudeNormalization

/-- Keep the sign of the written affine base; divide it by the magnitude of its nonzero slope. -/
def rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted.id ++ "BySlopeMagnitude"
    result := .app2 .mul (.pow (slopeMagnitude "d") (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (affinePower "a" "b" "m") (unitSlopePower "c" "d" "n"))]
    conditions := [.ne (.var "d") (.int 0)] }

def rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

/-- Real slope normalization is defined throughout the written source domain. -/
theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hd : env "d" ≠ 0 := by
    simp only [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation, Int.cast_zero, true_and] at hc
    tauto
  simp only [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, affinePower, unitSlopePower, slopeMagnitude,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true,
    ite_false, true_and, and_true, false_and, false_or, Bool.false_eq_true,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads] at hF ⊢
  obtain ⟨hD, heq⟩ := real_power_div_abs_scale hd hF.2
  have hp := abs_pos.mpr hd
  have h0 := hp.ne'
  simp only [PowerExtension.real] at hD
  refine ⟨by tauto, Or.inl hp, ?_⟩
  rw [← heq]
  ring

/-- Complex slope normalization is defined throughout the written source domain. -/
theorem rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_complex :
    rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hd : env "d" ≠ 0 := by
    simp only [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude, AllConditionsHold, ConditionHolds,
      TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation, Int.cast_zero, true_and] at hc
    tauto
  simp only [rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrintedBySlopeMagnitude, rubi01_01_01_02Rule050TwoLinearPowersRewritingAsPrinted, rubi01_01_01_02Rule050TwoLinearPowersRewriting, affinePower, unitSlopePower, slopeMagnitude,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true,
    ite_false, true_and, and_true, false_and, false_or, Bool.false_eq_true,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads] at hF ⊢
  obtain ⟨hD, heq⟩ := complex_power_div_norm_scale hd hF.2
  have hn := norm_pos_iff.mpr hd
  have h0 : (‖env "d"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hp : (‖env "d"‖ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hn
  simp only [PowerExtension.complex] at hD
  refine ⟨by tauto, Or.inl hp, ?_⟩
  rw [← heq]
  ring

end OSR.Rubi
