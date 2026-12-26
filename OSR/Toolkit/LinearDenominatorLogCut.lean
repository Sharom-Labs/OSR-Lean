module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The cut of `log(2 / (1 + e x / d))` -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- The argument of the logarithmic primitive used in inverse-function reductions. -/
def linearDenominatorLogArgument : Expr :=
  .app2 .mul (.int 2) (.pow (.app2 .add (.int 1)
    (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))

/-- For nonzero `d` and `e`, the logarithm's cut removes no open subset of the
integrand's domain. The only needed implication is `d + e x ≠ 0`. -/
theorem branchCutsAreThin_linearDenominatorLogArgument {E : HeadInterpretation ℂ} {F : Expr} {es : List Expr}
    (h : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] F es)
    (hF : ∀ env t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" t) F → env "d" + env "e" * t ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] F
      (linearDenominatorLogArgument :: es) := by
  refine branchCutsAreThin_cons_of_deriv h fun env hc t ht => ?_
  read_rule at hc
  refine ⟨fun v => (2 * (1 + env "e" * v * (env "d")⁻¹)⁻¹) *
    -(env "e" * (env "d" + env "e" * v)⁻¹), ht.mono fun v hv => ?_⟩
  have u0 := hF env v hv.1
  have sn := (hasLogarithmicDerivativeAt_two_div_one_add_mul_div hc.1 u0).hasDerivAt_and_ne_zero
    (neg_ne_zero.2 (mul_ne_zero hc.2 (inv_ne_zero u0)))
  have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div hc.1 u0).1
  simp only [linearDenominatorLogArgument]
  read_rule
  exact ⟨⟨hc.1, r0⟩, sn.1, sn.2⟩

end OSR.Toolkit
