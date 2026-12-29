module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules025To081
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting_not_holds_real : ¬ rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The constant principal square root adds no restriction over `ℂ`. -/
theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads .complex := by
  have hw := rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_complex
  refine ⟨hw.1, fun E hE => ?_⟩
  have h := (hw.2 E hE).2.2
  refine ⟨by simp [rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients], by simp [rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h ⊢
  intro env hc
  apply h env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  aesop

end OSR.Rubi
