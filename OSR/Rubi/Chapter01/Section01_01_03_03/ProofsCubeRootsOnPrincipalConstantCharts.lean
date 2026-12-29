module

public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsCubicBinomialCubeRootOverC
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PrincipalConstantAntiderivatives

@[expose] public section

/-!
# Cube-root formulas with no redundant definedness guard on the constant root

The cube-root factors in the original integration formulas play two different
roles. The root depending on `x` is differentiated, and its domain excludes
its branch cut. A root of a coefficient expression is constant with respect
to `x`. The principal-value statement gives this constant a value even when
the coefficient expression is a negative real.

The original proofs first work on an off-cut chart, then transport to the
principal-value statement by rotation. This file uses that transported
theorem, not the off-cut theorem: the latter would not discharge the same
premise. In the principal-value condition list, the written test `defined`
of the constant cube root asks only for a nonzero radicand. The remaining
coefficient tests imply that fact. This makes it possible to remove the test
without changing the result, the cut list, or the exceptional points.

The scalar inverse in the written root still requires a nonzero divisor.
The proof neither replaces the root by a real cube root nor changes which
principal value is used in the constant factor.

The deleted guard is implied before any substitution for the coordinate.
This also preserves the conditions for thinness of the excluded cuts.


The instance in each case uses a negative constant radicand and a nonreal
coordinate. It checks the coefficient conditions and the source domain,
not the antiderivative identity, which is proved for all admissible
assignments in the preceding theorem.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- The scalar base of the constant cube root is already nonzero. -/
def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart : CalculusRule :=
  { rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate with
    id := "integration.rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart"
    legacyId := rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.legacyId
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.heads : List HeadSemantics := []

/-- No angular restriction on the constant cube root is needed on the principal chart. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart_holds_complex :
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.heads .complex := by
  have H := antiderivative_on_principal_constant_chart (r := rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate) rfl
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.conditions
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex
  suffices ∀ (E : HeadInterpretation ℂ) env,
    (∀ c ∈ rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) →
    (∀ c ∈ rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) by
    have h := H this
    exact h
  intro E env hc c hm
  simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, List.mem_append, List.mem_singleton] at hm
  obtain hm | rfl := hm
  · exact hc c hm
  · simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, PrincipalDomain.complex,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_two, Complex.cpow_neg_one,
      mul_ne_zero_iff, inv_eq_zero] at hc ⊢
    grind

/-- A principal-domain point with the constant cube-root base on the negative real axis. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then 2 else 1
    (∀ c ∈ rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.conditions, ConditionHoldsWithPrincipalValues
      .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" (1 / 2 + Complex.I / 4)) rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart.body := by
  have hu : ((2 : ℂ) +  (1 / 2 + Complex.I / 4) ^ 3) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hnz : ((2 : ℂ) +  (1 / 2 + Complex.I / 4) ^ 3) ^ (1 / 3 : ℂ) ≠ 0 := by
    exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
  norm_num [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormOnPrincipalConstantChart,
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate,
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_two, Complex.cpow_natCast,
    intValue_complex_two, intValue_complex_neg_one, intValue_complex_three,
    Complex.mem_slitPlane_iff, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ext_iff] at hu ⊢
  simp_all [Complex.ext_iff]; grind

end OSR.Rubi
