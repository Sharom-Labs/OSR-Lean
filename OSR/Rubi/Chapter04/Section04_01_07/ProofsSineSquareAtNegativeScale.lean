module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.EllipticPiComplex

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The printed negative-scale selector does not guarantee a real normalized radicand. -/
def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted : CalculusRule :=
  { rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting with
    id := "integration.rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted"
    conditions := [.ge (.int 0) (.var "a")]
    offCutComplex := [] }

def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads : List HeadSemantics := []

private def negativeSineScaleEnv {K : Type} [Field K] (π : K) (s : String) : K :=
  if s = "a" then -1 else if s = "b" then 2 else if s = "e" then π / 2 else 1

private theorem sine_square_real_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted (negativeSineScaleEnv Real.pi) 0 := by
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, negativeSineScaleEnv, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · have hs : ∀ᶠ t : ℝ in 𝓝 0, 0 < -1 + 2 * Real.sin (Real.pi / 2 + t) ^ 2 :=
      (show Continuous (fun t : ℝ => -1 + 2 * Real.sin (Real.pi / 2 + t) ^ 2) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by norm_num [Real.sin_pi_div_two]))
    filter_upwards [hs] with t ht
    real_defined [CoverageReading.real, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, negativeSineScaleEnv,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, Function.update, intValue?_eq_some_iff, ht.le]

private theorem sine_square_complex_source (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted (negativeSineScaleEnv (Real.pi : ℂ)) 0 := by
  refine ⟨?_, ?_⟩
  · complex_defined [CoverageReading.complex, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, negativeSineScaleEnv, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  · have hs : ∀ᶠ t : ℂ in 𝓝 0, (-1 + 2 * Complex.sin ((Real.pi : ℂ) / 2 + t) ^ 2) ∈ Complex.slitPlane :=
      (show Continuous (fun t : ℂ => -1 + 2 * Complex.sin ((Real.pi : ℂ) / 2 + t) ^ 2) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.sin_pi_div_two]))
    filter_upwards [hs] with t ht
    complex_defined [CoverageReading.complex, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, negativeSineScaleEnv,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_natCast, Function.update, ht]

/-- At `a=-1`, `b=2`, `e=π/2`, `f=1`, and `x=0`, the source radicand is `1`,
but the radicand inside the written residual is `-1`. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted_not_holds_real :
    ¬ rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads .real := by
  intro h
  let r := rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted
  let E : HeadInterpretation ℝ := .none
  have hs := sine_square_real_source E
  have hp := h.2 E (by simp [HeadInterpretation.Admits, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl _ 0 hs.1 hs.2 r.integrals[0]
    (by simp [r, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting]) ?_ hp
  real_defined [r, CoverageReading.real, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, negativeSineScaleEnv, Real.sin_pi_div_two,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, Real.rpow_neg_one, Function.update]

/-- For the same witness, the negative residual radicand is on a moving complex cut. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted_not_holds_complex :
    ¬ rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads .complex := by
  intro h
  let r := rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted
  let E : HeadInterpretation ℂ := .none
  have hs := sine_square_complex_source E
  have hp := (h.2 E (by simp [HeadInterpretation.Admits, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.heads])).2.2
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl _ 0 hs.1 hs.2 r.integrals[0]
    (by simp [r, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting]) ?_ hp
  complex_defined [r, CoverageReading.complex, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, negativeSineScaleEnv, Complex.sin_pi_div_two,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_neg_one, Function.update,
    Complex.mem_slitPlane_iff]

/-- The written radicand, before normalization. -/
def sineSquareBase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b")
  (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))

/-- On the printed chart `a ≤ 0`, the scale `1-a` is always positive, even at `a=0`. -/
def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale : CalculusRule :=
  { rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted with
    id := "integration.rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale"
    result := .app2 .mul (.app2 .root (.app2 .sub (.int 1) (.var "a")) (.int 2)) (.var "I1")
    integrals := [("I1", .app2 .root (.app2 .div sineSquareBase (.app2 .sub (.int 1) (.var "a"))) (.int 2))] }

def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.heads : List HeadSemantics := []

/-- The same reduction is valid at every real source point of the printed selector. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale_holds_real :
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.heads .real := by
  refine ⟨by simp [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env hc t hF
  have ha : env "a" ≤ 0 := by
    real_defined [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation] at hc
    exact hc.elim le_of_lt (fun h => h.ge)
  have hp : 0 < 1 - env "a" := by linarith
  have H (x : ℝ) : Real.sqrt (1 - env "a") * Real.sqrt ((env "a" + env "b" * Real.sin (env "e" + env "f" * x) ^ 2) / (1 - env "a")) =
      Real.sqrt (env "a" + env "b" * Real.sin (env "e" + env "f" * x) ^ 2) := by
    rw [← Real.sqrt_mul hp.le, mul_comm (1 - env "a"), div_mul_cancel₀ _ hp.ne']
  constructor
  · intro i hi
    simp only [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, List.mem_singleton] at hi
    subst i
    filter_upwards [hF] with x hx
    real_defined [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, sineSquareBase,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two, Function.update,
      intValue?_eq_some_iff, hp.ne'] at hx ⊢
    exact div_nonneg hx hp.le
  · intro Φ hΦ
    have hd := hΦ ("I1", .app2 .root (.app2 .div sineSquareBase (.app2 .sub (.int 1) (.var "a"))) (.int 2)) (List.mem_singleton_self _)
    simp only [evalWithPowers, sineSquareBase, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, PowerExtension.real, real_root_two_eq, Real.rpow_two, Function.update, Int.cast_ofNat,
      Int.cast_one] at hd
    refine ⟨?_, ?_⟩
    · exact .of_forall fun x => by
        real_defined [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, assignmentWithIntegralValues]
        linarith
    · simpa [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, sineSquareBase, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, real_root_two_eq,
        Real.rpow_two, Function.update, assignmentWithIntegralValues, H] using hd.const_mul (Real.sqrt (1 - env "a"))

/-- A positive real normalization preserves the principal complex square root. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale_holds_complex :
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.heads .complex := by
  refine ⟨by simp [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale.heads, AllHeadsHaveMeaning], fun E _ => ⟨?_, ?_, ?_⟩⟩
  · intro _ env _ t ht
    exact (eventually_eventually_nhds.2 ht).frequently
  · simp [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting]
  · intro env hc t hF
    have ha : (env "a").im = 0 ∧ (env "a").re ≤ 0 := by
      norm_num [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hc
      rcases hc with ⟨hi, hlt⟩ | he
      · exact ⟨hi, hlt.le⟩
      · simp [← he]
    let R : ℝ := 1 - (env "a").re
    have hp : 0 < R := by dsimp [R]; linarith [ha.2]
    have hr : (R : ℂ) = 1 - env "a" := by apply Complex.ext <;> simp [R, ha.1]
    have hn : 1 - env "a" ≠ 0 := by rw [← hr]; exact_mod_cast hp.ne'
    let U := fun x : ℂ => env "a" + env "b" * Complex.sin (env "e" + env "f" * x) ^ 2
    have hS (x : ℂ) (hx : U x ∈ Complex.slitPlane ∨ U x = 0) :
        (U x / (1 - env "a") ∈ Complex.slitPlane ∨ U x / (1 - env "a") = 0) ∧
        ComplexFunctions.sqrt (U x) = ComplexFunctions.sqrt (R : ℂ) * ComplexFunctions.sqrt (U x / (1 - env "a")) := by
      rcases hx with hx | hx
      · obtain ⟨hd, he⟩ := mem_slitPlane_and_sqrt_of_pos_mul hp
          (show U x = (R : ℂ) * (U x / (1 - env "a")) by rw [hr]; field_simp) hx
        exact ⟨Or.inl hd, he⟩
      · simp [hx, ComplexFunctions.sqrt, Complex.zero_cpow (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
    have hsrc : ∀ᶠ x in 𝓝 t, U x ∈ Complex.slitPlane ∨ U x = 0 := by
      filter_upwards [hF] with x hx
      norm_num [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, Function.update, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, undefinedAtZerosOf, undefinedOnBranchCutsOf, U] at hx
      exact hx.2
    constructor
    · intro i hi
      simp only [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, List.mem_singleton] at hi
      subst i
      filter_upwards [hsrc] with x hx
      have hh := (hS x hx).1
      complex_defined [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, sineSquareBase, Function.update, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_natCast, U, hn, hh]
      simpa [U, hn] using hh

    · intro Φ hΦ
      have hd := hΦ ("I1", .app2 .root (.app2 .div sineSquareBase (.app2 .sub (.int 1) (.var "a"))) (.int 2)) (List.mem_singleton_self _)
      simp [evalWithPowers, sineSquareBase, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Function.update, ← hr, U] at hd
      refine ⟨?_, ?_⟩
      · exact .of_forall fun x => by
          complex_defined [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
            PowerExtension.complexWithHeads, Function.update, assignmentWithIntegralValues]
      · have hEq := (hS t hsrc.self_of_nhds).2
        simp only [← hr, U] at hEq
        simpa [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewriting, evalWithPowers, undefinedAtZerosOf, undefinedOnBranchCutsOf, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
          Complex.cpow_natCast, Function.update, assignmentWithIntegralValues, ← hr, U, ← hEq] using
          hd.const_mul (ComplexFunctions.sqrt (R : ℂ))

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted_covered_by_variants_real :
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.CoveredByVariants [] [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · exact ⟨.none, negativeSineScaleEnv Real.pi, 0, by simp [HeadInterpretation.Admits], sine_square_real_source _⟩
  · intro E _ env t h
    exact ⟨rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, List.mem_singleton_self _, h⟩

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted_covered_by_variants_complex :
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAsPrinted.CoveredByVariants [] [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · exact ⟨.none, negativeSineScaleEnv (Real.pi : ℂ), 0, by simp [HeadInterpretation.Admits], sine_square_complex_source _⟩
  · intro E _ env t h
    exact ⟨rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingByPositiveScale, List.mem_singleton_self _, h⟩

end OSR.Rubi
