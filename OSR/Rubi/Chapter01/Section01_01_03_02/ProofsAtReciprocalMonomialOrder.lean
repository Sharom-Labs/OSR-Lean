module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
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
theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction_not_holds_real :
    ¬ rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction
  let env : String → ℝ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · have u : ContinuousAt (fun t : ℝ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℝ => 1 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := u.eventually (lt_mem_nhds (by norm_num))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 1 + t ^ 2 := Q₁.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h0, h1] with t hpos hb1
    real_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env, hpos, hb1, hpos.ne', hb1.ne', Function.update]
  · intro Φ
    real_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the reciprocal monomial order the source is regular near `x=1`, but the written result divides by `m+1`. -/
theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction_not_holds_complex :
    ¬ rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction
  let env : String → ℂ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "n" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env]
  · have u : ContinuousAt (fun t : ℂ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℂ => 1 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℂ), (t) ∈ Complex.slitPlane := u.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℂ), (1 + t ^ 2) ∈ Complex.slitPlane := Q₁.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h0, h1] with t hpos hb1
    complex_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env, hpos, hb1, Complex.slitPlane_ne_zero hpos, Complex.slitPlane_ne_zero hb1]
  · intro Φ
    complex_defined [r, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, env]

/-- At `m=-1`, raise the binomial order instead of dividing by `m+1`. -/
def rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial : CalculusRule :=
  {rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction with
    id := rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction.id ++ "AtReciprocalMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:51"
    result := (.app2 .mul (.pow (.var "a") (.int (-1))) (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.var "x") (.var "n"))))]
    conditions := [.eq (.var "m") (.int (-1)), .ne (.var "a") (.int 0), .int (.var "p"), .gt (.int 0) (.var "p")] }

private theorem reciprocal_62_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.conditions rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.body rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.result rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨hm, hA, _, _⟩ := hcs
  obtain ⟨hW, hX, hY⟩ := hF
  have hY' := hY.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have H := (h₁.add ((h₂.const_mul b).const_mul (-1))).const_mul (a)⁻¹
  convert H using 1
  · ext t
    simp [Pi.add_apply]
  · simp only [neg_one_mul]
    rw [K.pow_add_one _ (K.ne_zero _ _ hY.self_of_nhds)]
    field_simp [hA]
    ring_nf

theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial_holds_real :
    rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.HoldsForAllExponents .real :=
  reciprocal_62_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial_holds_complex :
    rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionAtReciprocalMonomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_62_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- At the reciprocal monomial order the source is regular near `x=1`, but the written result divides by `m+1`. -/
theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction_not_holds_real :
    ¬ rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction
  let env : String → ℝ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "a1" ∨ s = "a2" ∨ s = "n" then 2 else if s = "b2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · have u : ContinuousAt (fun t : ℝ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℝ => 2 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := u.eventually (lt_mem_nhds (by norm_num))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 2 + t ^ 2 := Q₁.eventually (lt_mem_nhds (by norm_num))
    have Q₂ : ContinuousAt (fun t : ℝ => 2 + -(t ^ 2)) 1 := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 2 + -(t ^ 2) := Q₂.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h0, h1, h2] with t hpos hb1 hb2
    real_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env, hpos, hb1, hb2, hpos.ne', hb1.ne', hb2.ne', Function.update]
  · intro Φ
    real_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the reciprocal monomial order the source is regular near `x=1`, but the written result divides by `m+1`. -/
theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction_not_holds_complex :
    ¬ rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction
  let env : String → ℂ := fun s => if s = "m" ∨ s = "p" then -1 else if s = "a1" ∨ s = "a2" ∨ s = "n" then 2 else if s = "b2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env]
  · have u : ContinuousAt (fun t : ℂ => t) 1 := continuousAt_id
    have Q₁ : ContinuousAt (fun t : ℂ => 2 + t ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (1 : ℂ), (t) ∈ Complex.slitPlane := u.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have h1 : ∀ᶠ t in 𝓝 (1 : ℂ), (2 + t ^ 2) ∈ Complex.slitPlane := Q₁.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have Q₂ : ContinuousAt (fun t : ℂ => 2 + -(t ^ 2)) 1 := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (1 : ℂ), (2 + -(t ^ 2)) ∈ Complex.slitPlane := Q₂.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [h0, h1, h2] with t hpos hb1 hb2
    complex_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env, hpos, hb1, hb2, Complex.slitPlane_ne_zero hpos, Complex.slitPlane_ne_zero hb1, Complex.slitPlane_ne_zero hb2]
  · intro Φ
    complex_defined [r, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, env]

/-- At `m=-1`, raise the binomial order instead of dividing by `m+1`. -/
def rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial : CalculusRule :=
  {rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction.id ++ "AtReciprocalMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:53"
    result := (.app2 .mul (.pow (.app2 .mul (.var "a1") (.var "a2")) (.int (-1))) (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.var "x") (.var "n")))))]
    conditions := [.eq (.var "m") (.int (-1)), .ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .int (.var "p"), .gt (.int 0) (.var "p")] }

private theorem reciprocal_64_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.conditions rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.body rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.result rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a1" = a₁, env "a2" = a₂, env "b1" = b₁, env "b2" = b₂, env "c" = c, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨hm, hA, hidentity, _, _⟩ := hcs
  obtain ⟨⟨hW, hX, hY⟩, _, hZ⟩ := hF
  have hY' := hY.mono fun _ hx => K.defined_add_one hx
  have hZ' := hZ.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have H := (h₁.add ((h₂.const_mul (b₁ * b₂)).const_mul (-1))).const_mul (a₁ * a₂)⁻¹
  convert H using 1
  · ext t
    simp [Pi.add_apply]
  · simp only [neg_one_mul]
    rw [K.pow_add_one _ (K.ne_zero _ _ hY.self_of_nhds), K.pow_add_one _ (K.ne_zero _ _ hZ.self_of_nhds)]
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hA.1 hA.2)]
    generalize P.pow (c * t) m = W
    generalize P.pow (a₁ + b₁ * P.pow t n) p = Y
    generalize P.pow (a₂ + b₂ * P.pow t n) p = Z
    generalize P.pow t n = X
    linear_combination -(W * Y * Z * X) * hidentity

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial_holds_real :
    rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.HoldsForAllExponents .real :=
  reciprocal_64_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial_holds_complex :
    rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionAtReciprocalMonomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_64_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
