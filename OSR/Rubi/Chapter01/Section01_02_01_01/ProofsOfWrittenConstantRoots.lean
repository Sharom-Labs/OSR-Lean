module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_01Rule007OneOverQuadraticRewriting_not_holds_real : ¬ rubi01_02_01_01Rule007OneOverQuadraticRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_01Rule007OneOverQuadraticRewriting
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_01Rule007OneOverQuadraticRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_01Rule007OneOverQuadraticRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_01Rule007OneOverQuadraticRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The printed rule uses the same auxiliary semantics as its proved form. -/
noncomputable def rubi01_02_01_01Rule007OneOverQuadraticRewriting.heads : List HeadSemantics := rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients.heads

/-- The constant principal square root adds no restriction over `ℂ`. -/
theorem rubi01_02_01_01Rule007OneOverQuadraticRewriting_holds_complex : rubi01_02_01_01Rule007OneOverQuadraticRewriting.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule007OneOverQuadraticRewriting.heads .complex := by
  have hw := rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients_holds_complex
  refine ⟨hw.1, fun E hE => ?_⟩
  have h := (hw.2 E hE).2.2
  refine ⟨by simp [rubi01_02_01_01Rule007OneOverQuadraticRewriting, rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients], by simp [rubi01_02_01_01Rule007OneOverQuadraticRewriting, rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi01_02_01_01Rule007OneOverQuadraticRewriting, rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h ⊢
  intro env hc
  apply h env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  aesop

end OSR.Rubi
