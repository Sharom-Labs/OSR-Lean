module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- A nonzero difference of squares rules out the zero sum. -/
def squareDifferenceNonzero (a b : String) : Condition :=
  .ne (.app2 .add (.pow (.var a) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var b) (.int 2)))) (.int 0)

/-- The endpoint root used in the elliptic ratio substitution. -/
def ratioRootNonzero (a b c d : String) : Condition :=
  .ne (.app2 .root (.app2 .mul (.app2 .add (.var a) (.var b))
    (.pow (.app2 .add (.var c) (.var d)) (.int (-1)))) (.int 2)) (.int 0)

theorem ratioRootNonzero_of_squareDifferenceNonzero (E : HeadInterpretation ℂ) (env : String → ℂ) (a b c d : String)
    (ha : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (squareDifferenceNonzero a b))
    (hc : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (squareDifferenceNonzero c d)) :
    ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (ratioRootNonzero a b c d) := by
  have sum_ne {u v : ℂ} (h : u^2 - v^2 ≠ 0) : u + v ≠ 0 := by
    intro e
    apply h
    calc
      u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      _ = 0 := by rw [e, mul_zero]
  have eval_sq (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 2 = u ^ 2 := Complex.cpow_two u
  have eval_inv (u : ℂ) : (PowerExtension.complexWithHeads E).pow u (-1) = u⁻¹ := Complex.cpow_neg_one u
  have hA := ha.2.2
  have hC := hc.2.2
  norm_num [squareDifferenceNonzero, ConditionHoldsWithPrincipalValues, evalWithPowers, eval_sq] at hA hC
  have h1 := sum_ne (by simpa [sub_eq_add_neg] using hA)
  have h2 := sum_ne (by simpa [sub_eq_add_neg] using hC)
  norm_num [ratioRootNonzero, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    eval_inv, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff, h2]
  simpa [ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff] using mul_ne_zero h1 (inv_ne_zero h2)

/-- Remove an implied condition from a complex closed form without changing its chart. -/
theorem holds_complex_antiderivative_of_implied_conditions {rule : CalculusRule} {heads : List HeadSemantics}
    {guards : List Condition} (hshape : rule.shape = .antideriv)
    (himplies : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ guards, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ rule.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c)
    (h : rule.HoldsForAllExponentsWithHeads heads .complex) :
    ({rule with conditions := guards}).HoldsForAllExponentsWithHeads heads .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have h' := h.2 E hE
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, hshape,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at h' ⊢
  exact ⟨fun hn env hc => h'.1 hn env (himplies E env hc),
    fun env hc => h'.2.1 env (himplies E env hc), fun env hc => h'.2.2 env (himplies E env hc)⟩

/-- A nonreal phase where both affine radicands are off their cuts. -/
noncomputable def squareRatioSample (s : String) : ℂ :=
  if s = "a" then 3 else if s = "c" then 2 else if s = "e" then ↑(Real.arsinh 1) * Complex.I else 1

theorem squareRatioSample_sin : Complex.sin (↑(Real.arsinh 1) * Complex.I) = Complex.I := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, Real.sinh_arsinh, Complex.ofReal_one, one_mul]

theorem squareRatioSample_csc : ComplexFunctions.csc (↑(Real.arsinh 1) * Complex.I) = -Complex.I := by
  simp [ComplexFunctions.csc, squareRatioSample_sin, Complex.inv_I]

end OSR.Toolkit
