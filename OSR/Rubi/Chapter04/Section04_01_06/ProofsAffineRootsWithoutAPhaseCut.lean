module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules004To018
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev affinePhaseRadiusSquared : Expr := .app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))

/-- Restore the two printed tests, without requiring the auxiliary angle to exist. -/
def affinePhaseRootsAsPrinted (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "AsPrinted"
    conditions := [.ne affinePhaseRadiusSquared (.int 0),
      .gt (.app2 .add (.var "a") (.app2 .root affinePhaseRadiusSquared (.int 2))) (.int 0)] }

private def phaseCutRootSample (s : String) : ℂ :=
  if s = "a" then 2 else if s = "b" then -1 else if s = "e" then 1 else 0

private theorem phase_cut_root_sample_near : ∀ᶠ x : ℂ in 𝓝 0, (2 - Complex.cos x) ∈ Complex.slitPlane := by
  have H : Continuous (fun x : ℂ => 2 - Complex.cos x) := continuous_const.sub Complex.continuous_cos
  exact H.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem phase_cut_root_sample_head_undefined {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.atan2]) :
    ¬ E.headDefined ⟨"rubi1", "Atan2"⟩ [(-1 : ℂ), 0] := by
  intro h
  have hh := hE Heads.atan2 (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.atan2] at hh
  have hd := (hh [(-1 : ℂ), 0]).2.1 h
  exact (show ¬ Heads.ComplexAtan2Domain ((-1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) by
    rw [Heads.complexAtan2Domain_ofReal]; norm_num) (by simpa using hd)

def rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted : CalculusRule := affinePhaseRootsAsPrinted rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting

def rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted.heads : List HeadSemantics := rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.heads

/-- At `a=2`, `b=−1`, `c=d=0`, and `e=1`, the source is regular at zero but the constant phase lies on its logarithmic cut. -/
theorem rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted_not_holds_complex :
    ¬ rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl phaseCutRootSample (0 : ℂ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting]) ?_
    (by simpa only [r, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)
  · complex_defined [r, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, affinePhaseRadiusSquared, phaseCutRootSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.sqrt, Complex.cpow_natCast]
  · filter_upwards [phase_cut_root_sample_near] with v hv
    have hv' : (2 + -Complex.cos v) ∈ Complex.slitPlane := by simpa [sub_eq_add_neg] using hv
    complex_defined [r, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, phaseCutRootSample, hv',
      Complex.slitPlane_ne_zero hv', complex_sqrt_eq_zero, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hbad := phase_cut_root_sample_head_undefined hE
    complex_defined [r, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, phaseCutRootSample, hbad, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

def rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted : CalculusRule := affinePhaseRootsAsPrinted rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting

def rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted.heads : List HeadSemantics := rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.heads

/-- At `a=2`, `b=−1`, `c=d=0`, and `e=1`, the source is regular at zero but the constant phase lies on its logarithmic cut. -/
theorem rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted_not_holds_complex :
    ¬ rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl phaseCutRootSample (0 : ℂ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting]) ?_
    (by simpa only [r, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)
  · complex_defined [r, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, affinePhaseRadiusSquared, phaseCutRootSample,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ComplexFunctions.sqrt, Complex.cpow_natCast]
  · filter_upwards [phase_cut_root_sample_near] with v hv
    have hv' : (2 + -Complex.cos v) ∈ Complex.slitPlane := by simpa [sub_eq_add_neg] using hv
    complex_defined [r, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, phaseCutRootSample, hv',
      Complex.slitPlane_ne_zero hv', complex_sqrt_eq_zero, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hbad := phase_cut_root_sample_head_undefined hE
    complex_defined [r, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingAsPrinted, affinePhaseRootsAsPrinted, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, phaseCutRootSample, hbad, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Express the single harmonic as a Laurent polynomial in `exp(i*(d+e*x))`.
This changes the residual only and does not require any choice of phase. -/
def affinePhaseLaurentRadicand : Expr :=
  let i := .app2 .root (.int (-1)) (.int 2)
  let w := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let z := .app2 .mul w i
  let c := .app2 .mul (.var "c") i
  .app2 .add (.var "a") (.app2 .mul (.pow (.int 2) (.int (-1)))
    (.app2 .add
      (.app2 .mul (.app2 .sub (.var "b") c) (.app1 .exp z))
      (.app2 .mul (.app2 .add (.var "b") c) (.app1 .exp (.app1 .neg z)))))

private theorem sqrt_neg_one_phase : ComplexFunctions.sqrt (-1) = Complex.I := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), Complex.log_neg_one]
  rw [show (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ = ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

private theorem affine_phase_laurent_eq (a b c w : ℂ) :
    a + (2 : ℂ)⁻¹ * ((b - c * Complex.I) * Complex.exp (w * Complex.I) +
      (b + c * Complex.I) * Complex.exp (-(w * Complex.I))) = a + b * Complex.cos w + c * Complex.sin w := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  linear_combination -(c * Complex.sin w) * Complex.I_sq

private theorem phase_laurent_radicand_eval (env : String → ℂ) (v : ℂ) :
    evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) affinePhaseLaurentRadicand =
      env "a" + env "b" * Complex.cos (env "d" + env "e" * v) + env "c" * Complex.sin (env "d" + env "e" * v) := by
  simpa [affinePhaseLaurentRadicand, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
    Function.update, sqrt_neg_one_phase, Complex.cpow_neg_one] using affine_phase_laurent_eq (env "a") (env "b") (env "c") (env "d" + env "e" * v)

private theorem phase_laurent_radicand_defined (vs : List String) (env : String → ℂ) :
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex vs env affinePhaseLaurentRadicand := by
  complex_defined [affinePhaseLaurentRadicand, ComplexFunctions.sqrt, Expr.closed, List.any_nil]

def rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm : CalculusRule :=
  { rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm"
    conditions := []
    integrals := [("I1", (.app2 .root affinePhaseLaurentRadicand (.int 2)))] }

theorem rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm_holds_complex :
    rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm.HoldsForAllExponents .complex := by
  intro env _ t hF
  have hEval (v : ℂ) : evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      (.app2 .root affinePhaseLaurentRadicand (.int 2)) = evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.body := by
    simp only [rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, evalWithPowers]
    rw [phase_laurent_radicand_eval]
    simp [PowerExtension.complex, FieldInterpretation.complex, Complex.cpow_natCast, Function.update]
  have hDef (v : ℂ) (hv : HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
        rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v) rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting.body) :
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables
        (Function.update env "x" v) (.app2 .root affinePhaseLaurentRadicand (.int 2)) := by
    have hR := phase_laurent_radicand_defined rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v)
    simp only [rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm, rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewriting, HasValueOffCuts, evalWithPowers] at hv ⊢
    rw [phase_laurent_radicand_eval]
    simp (config := {decide := true}) only [Function.update, FieldInterpretation.complex, PowerExtension.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Complex.cpow_natCast,
      true_and, and_true, hR] at hv ⊢
    exact ⟨hR, hv⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · have hi' : i = ("I1", (.app2 .root affinePhaseLaurentRadicand (.int 2))) := List.mem_singleton.1 hi
    subst i
    exact hF.mono hDef
  · have hd := hΦ ("I1", (.app2 .root affinePhaseLaurentRadicand (.int 2))) (by simp [rubi04_01_06Rule007SqrtOfLinearInCosAndSinRewritingInLaurentForm])
    have hd' : HasDerivAt (Φ "I1") (evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" t) (.app2 .root affinePhaseLaurentRadicand (.int 2))) t := hd
    rw [hEval] at hd'
    exact ⟨.of_forall fun _ => trivial, hd'⟩

def rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm : CalculusRule :=
  { rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm"
    conditions := []
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1)))))] }

theorem rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm_holds_complex :
    rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm.HoldsForAllExponents .complex := by
  intro env _ t hF
  have hEval (v : ℂ) : evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1)))) = evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.body := by
    simp only [rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, evalWithPowers]
    rw [phase_laurent_radicand_eval]
    simp [PowerExtension.complex, FieldInterpretation.complex, Complex.cpow_natCast, Function.update]
  have hDef (v : ℂ) (hv : HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
        rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v) rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting.body) :
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables
        (Function.update env "x" v) (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1)))) := by
    have hR := phase_laurent_radicand_defined rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v)
    simp only [rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm, rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewriting, HasValueOffCuts, evalWithPowers] at hv ⊢
    rw [phase_laurent_radicand_eval]
    simp (config := {decide := true}) only [Function.update, FieldInterpretation.complex, PowerExtension.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Complex.cpow_natCast,
      true_and, and_true, hR] at hv ⊢
    exact ⟨⟨hR, hv.1⟩, hv.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · have hi' : i = ("I1", (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1))))) := List.mem_singleton.1 hi
    subst i
    exact hF.mono hDef
  · have hd := hΦ ("I1", (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1))))) (by simp [rubi04_01_06Rule017OneOverSqrtOfLinearInCosAndSinRewritingInLaurentForm])
    have hd' : HasDerivAt (Φ "I1") (evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" t) (.app2 .mul (.int 1) (.pow (.app2 .root affinePhaseLaurentRadicand (.int 2)) (.int (-1))))) t := hd
    rw [hEval] at hd'
    exact ⟨.of_forall fun _ => trivial, hd'⟩

end OSR.Rubi
