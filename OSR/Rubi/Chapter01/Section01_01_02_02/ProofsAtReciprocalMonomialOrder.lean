module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Recurrences at the reciprocal monomial order

The displayed divisor `m+1` excludes `m=-1`. Multiply by each binomial
and split off the terms from its constant coefficient. This shifts
`p` by one without changing the source or introducing a quotient
of principal powers. On the reciprocal-monomial branch the original
selector says that `p` is a negative integer, so the shift goes towards zero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_two, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- At the reciprocal monomial order the source is regular near `x=1`, but the written result divides by `m+1`. -/
theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction_not_holds_real :
    ¬ rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℝ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · have u : ContinuousAt (fun t : ℝ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℝ => 1 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := u.eventually (lt_mem_nhds (by norm_num))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 1 + t ^ 2 := Q₁.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h0, h1] with t hpos hb1
    real_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env, hpos, hb1, hpos.ne', hb1.ne', Function.update]
  · intro Φ
    real_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the reciprocal monomial order the source is regular near `x=1`, but the written result divides by `m+1`. -/
theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction_not_holds_complex :
    ¬ rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℂ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env]
  · have u : ContinuousAt (fun t : ℂ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℂ => 1 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℂ), (t) ∈ Complex.slitPlane := u.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℂ), (1 + t ^ 2) ∈ Complex.slitPlane := Q₁.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h0, h1] with t hpos hb1
    complex_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env, hpos, hb1, Complex.slitPlane_ne_zero hpos, Complex.slitPlane_ne_zero hb1]
  · intro Φ
    complex_defined [r, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, env]

/-- At `m=-1`, raise the binomial order instead of dividing by `m+1`. -/
def rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial : CalculusRule :=
  {rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction.id ++ "AtReciprocalMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:27"
    result := (.app2 .mul (.pow (.var "a") (.int (-1))) (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.var "x") (.int 2))))]
    conditions := [.eq (.var "m") (.int (-1)), .ne (.var "a") (.int 0), .int (.var "p"), .gt (.int 0) (.var "p")] }

private theorem reciprocal_26_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.conditions rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.body rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.result rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨hm, hA, _, _⟩ := hcs
  obtain ⟨hW, hY⟩ := hF
  have hY' := hY.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have H := (h₁.add ((h₂.const_mul b).const_mul (-1))).const_mul (a)⁻¹
  convert H using 1
  · ext t
    simp [Pi.add_apply]
  · rw [K.pow_add_one _ (K.ne_zero _ _ hY.self_of_nhds)]
    field_simp [hA]
    ring_nf

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial_holds_real :
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.HoldsForAllExponents .real :=
  reciprocal_26_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial_holds_complex :
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionAtReciprocalMonomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_26_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
