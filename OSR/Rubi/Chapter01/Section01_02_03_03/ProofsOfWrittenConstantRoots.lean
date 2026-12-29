module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion_not_holds_real : ¬ rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion
  let env : String → ℝ := fun key => if key = "n2" then 2 else if key = "q" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, env, intValue?_eq_some_iff, FieldInterpretation.real] <;> exact fun k hk => not_intCast_of_not_dvd (x := (1 : ℝ) / 2) 1 2 (by norm_num) (by norm_num) ⟨k, hk⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- The constant principal square root adds no restriction over `ℂ`. -/
theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion_holds_complex : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion.HoldsForAllExponents .complex := by
  have h := rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansion, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients] at h ⊢
  intro env hc
  apply h env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  aesop

end OSR.Rubi
